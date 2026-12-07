module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.RobertsonWalker.Spacetime
public import Papers.arxiv_2607_11592.SectionalCurvature
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Geometry.Lie.SpecialLinear
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Curvature
import TauCeti.Geometry.Manifold.Riemannian.LieGroup.LeftInvariant
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Curvature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Prod

/-!
# The Lorentzian Problem on $SU(2)$: Constant-Curvature Spacetimes and Corollary 4

Constant-sectional-curvature 3D Lorentzian model spacetimes and Corollary 4 of
`main.tex` (absence of local isometries between arbitrary nonempty open neighborhoods of
Lorentzian $\mathrm{SU}(2)$ and Minkowski, de Sitter, or anti-de Sitter 3-space):
1. 3D Minkowski space (`minkowskiMetric3`), flatness (`sectionalCurvature_minkowskiMetric3 = 0`),
   and open-neighborhood/global non-isometry with `SU2` (`not_isLocalIsometry_su2_minkowski3`,
   `not_isLocalIsometry_minkowski3_su2`).
2. General constant-curvature criterion for generalized Robertson--Walker (GRW) warped-product
   spacetimes (`grwWarpedMetric_sectionalCurvature_eq_const`).
3. 3D de Sitter space $dS_3 = \mathbb{R} \times_{\cosh t} S^2$ (`DeSitter3`, `deSitter3Metric`)
   of constant sectional curvature `+1` (`sectionalCurvature_deSitter3`), and open-neighborhood
   GRW chart $(-\pi/2, \pi/2) \times_{\cos t} \mathbb{H}^2$ (`AntiDeSitter3GRW`,
   `antiDeSitter3GRWMetric`) of constant sectional curvature `-1`.
4. Global 3D anti-de Sitter space $\mathrm{AdS}_3 \cong \mathrm{SL}(2, \mathbb{R})$
   (`AntiDeSitter3`, `antiDeSitter3Metric`) with its bi-invariant Killing metric of signature
   `(2, 1)` and constant sectional curvature `-1` (`sectionalCurvature_antiDeSitter3`), and all
   forward/converse Corollary 4 open-neighborhood non-isometry theorems
   (`not_isLocalIsometry_su2_deSitter3`, `not_isLocalIsometry_deSitter3_su2`,
   `not_isLocalIsometry_su2_antiDeSitter3`, `not_isLocalIsometry_antiDeSitter3_su2`).

## Main declarations

* `Papers.arxiv_2607_11592.minkowski3LeviCivita`,
  `Papers.arxiv_2607_11592.sectionalCurvature_minkowskiMetric3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_su2_minkowski3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_minkowski3_su2`
* `Papers.arxiv_2607_11592.grwWarpedMetric_sectionalCurvature_eq_const`
* `Papers.arxiv_2607_11592.DeSitter3`, `Papers.arxiv_2607_11592.deSitter3Metric`,
  `Papers.arxiv_2607_11592.sectionalCurvature_deSitter3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_su2_deSitter3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_deSitter3_su2`
* `Papers.arxiv_2607_11592.AntiDeSitter3`, `Papers.arxiv_2607_11592.antiDeSitter3Metric`,
  `Papers.arxiv_2607_11592.sectionalCurvature_antiDeSitter3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_su2_antiDeSitter3`,
  `Papers.arxiv_2607_11592.not_isLocalIsometry_antiDeSitter3_su2`
* `Papers.arxiv_2607_11592.AntiDeSitter3GRW`, `Papers.arxiv_2607_11592.antiDeSitter3GRWMetric`,
  `Papers.arxiv_2607_11592.sectionalCurvature_antiDeSitter3GRW`

## Source correspondence

* `main.tex` (`arXiv:2607.11592v1`), Section 5 (Corollary 4).
-/

public section

open Bundle CovariantDerivative FiberBundle Function Manifold Metric Set TopologicalSpace
  VectorField
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. 3D Minkowski Space (`minkowskiMetric3`) -/

/-- Levi-Civita covariant derivative of 3D Minkowski space `minkowskiMetric3`. -/
def minkowski3LeviCivita :
    CovariantDerivative 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
  minkowskiMetric3.leviCivitaConnection

/-- Smoothness instance for `minkowski3LeviCivita`. -/
scoped instance instContMDiffCovariantDerivativeMinkowski3 :
    ContMDiffCovariantDerivative minkowski3LeviCivita ∞ :=
  minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

private lemma isLeviCivitaConnection_flatCov_minkowski3 :
    minkowskiMetric3.IsLeviCivitaConnection
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))) := by
  refine ⟨?_, torsion_leviCivitaConnection_eq_zero _⟩
  rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]; intro x Y Z hY hZ v
  let Y₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ NormedSpace.fromTangentSpace y (Y y)
  let Z₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y ↦ NormedSpace.fromTangentSpace y (Z y)
  have hfY : DifferentiableAt ℝ Y₀ x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  have hfZ : DifferentiableAt ℝ Z₀ x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hZ
  have hd := (minkowskiBilin3CLM.isBoundedBilinearMap.hasFDerivAt (p := (Y₀ x, Z₀ x))).comp x
    (hfY.hasFDerivAt.prodMk hfZ.hasFDerivAt)
  have hY' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfY
    (NormedSpace.fromTangentSpace x v)
  have hZ' := leviCivitaConnection_eq_fderiv_model_space (x := x) hfZ
    (NormedSpace.fromTangentSpace x v)
  change NormedSpace.fromTangentSpace x ((CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) Y x
        ((NormedSpace.fromTangentSpace x).symm (NormedSpace.fromTangentSpace x v))) =
    fderiv ℝ Y₀ x (NormedSpace.fromTangentSpace x v) at hY'
  change NormedSpace.fromTangentSpace x ((CovariantDerivative.leviCivitaConnection
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))) Z x
        ((NormedSpace.fromTangentSpace x).symm (NormedSpace.fromTangentSpace x v))) =
    fderiv ℝ Z₀ x (NormedSpace.fromTangentSpace x v) at hZ'
  rw [ContinuousLinearEquiv.symm_apply_apply] at hY' hZ'
  have hfun : (fun y ↦ minkowskiMetric3 y (Y y) (Z y)) = (fun p : EuclideanSpace ℝ (Fin 3) ×
      EuclideanSpace ℝ (Fin 3) ↦ minkowskiBilin3CLM p.1 p.2) ∘ fun y ↦ (Y₀ y, Z₀ y) :=
    funext fun y ↦ minkowskiMetric3_apply y (Y y) (Z y)
  rw [mvfderiv_eq_fderiv, hfun, hd.fderiv, minkowskiMetric3_apply, minkowskiMetric3_apply]
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    IsBoundedBilinearMap.deriv_apply]
  exact (congrArg₂ (· + ·) (congrArg (minkowskiBilin3CLM (Y₀ x)) hZ'.symm)
    (congrArg (fun w ↦ minkowskiBilin3CLM w (Z₀ x)) hY'.symm)).trans (add_comm _ _)

/-- 3D Minkowski space has vanishing sectional curvature on every non-degenerate 2-plane. -/
theorem sectionalCurvature_minkowskiMetric3 (x : EuclideanSpace ℝ (Fin 3))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x)
    (hnd : minkowskiMetric3.IsNonDegeneratePlane x u v) :
    minkowskiMetric3.sectionalCurvature minkowski3LeviCivita x u v = 0 := by
  let flatCov := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
    (EuclideanSpace ℝ (Fin 3))
  refine minkowskiMetric3.sectionalCurvature_eq_of_curvatureTensor minkowski3LeviCivita x 0
    (fun w a b ↦ ?_) hnd
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_section_eq
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ w
  obtain ⟨A, hA, rfl⟩ := exists_contMDiff_section_eq
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ a
  obtain ⟨B, hB, rfl⟩ := exists_contMDiff_section_eq
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ∞ b
  have hcongr : ∀ ⦃σ : Π y : EuclideanSpace ℝ (Fin 3),
        TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y⦄ ⦃y : EuclideanSpace ℝ (Fin 3)⦄,
      MDiffAt (T% σ) y → minkowski3LeviCivita σ y = flatCov σ y := fun σ _ hσ ↦
    ContinuousLinearMap.ext fun v ↦
      minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection.uniqueness
        isLeviCivitaConnection_flatCov_minkowski3 hσ v
  have hmd (X : Π y : EuclideanSpace ℝ (Fin 3), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y)
      (hX : CMDiff ∞ (T% X)) : MDiffAt (T% (fun y ↦ flatCov B y (X y))) x :=
    ((flatCov.contMDiff_apply hX (by simpa using hB)).mdifferentiable (by simp)) x
  rw [minkowski3LeviCivita.curvatureTensor_apply x hW hA hB,
    CovariantDerivative.curvatureOperator_congr_covariantDerivative
      (cov := minkowski3LeviCivita) (cov' := flatCov) hcongr
      (hB.mdifferentiable (by simp)) (hmd W hW) (hmd A hA),
    ← flatCov.curvatureTensor_apply x hW hA hB,
    curvatureTensor_leviCivitaConnection_model_space x, zero_smul]; simp

/-- No nonempty open `U ⊆ SU2` admits a local isometry into `minkowskiMetric3`. -/
theorem not_isLocalIsometry_su2_minkowski3 (U : Opens SU2) [Nonempty U]
    (φ : U → EuclideanSpace ℝ (Fin 3)) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry minkowskiMetric3 φ :=
  not_isLocalIsometry_open_su2_of_constantSectionalCurvature (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 U φ

/-- No nonempty open `V ⊆ ℝ³` (`minkowskiMetric3`) admits a local isometry into `SU2`. -/
theorem not_isLocalIsometry_minkowski3_su2 (V : Opens (EuclideanSpace ℝ (Fin 3))) [Nonempty V]
    (φ : V → SU2) :
    ¬ (minkowskiMetric3.restrictOpenTangentSpace V).IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2 (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 V φ

/-- No nonempty open `U ⊆ SU2` admits a local isometry into open `V ⊆ ℝ³` (`minkowskiMetric3`). -/
theorem not_isLocalIsometry_su2_minkowski3_open (U : Opens SU2) [Nonempty U]
    (V : Opens (EuclideanSpace ℝ (Fin 3))) (φ : U → V) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry
        (minkowskiMetric3.restrictOpenTangentSpace V) φ :=
  not_isLocalIsometry_open_su2_to_open (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 U V φ

/-- No nonempty open `V ⊆ ℝ³` (`minkowskiMetric3`) admits a local isometry into open `U ⊆ SU2`. -/
theorem not_isLocalIsometry_minkowski3_su2_open (V : Opens (EuclideanSpace ℝ (Fin 3))) [Nonempty V]
    (U : Opens SU2) (φ : V → U) :
    ¬ (minkowskiMetric3.restrictOpenTangentSpace V).IsLocalIsometry
        (su2LorentzianMetric.restrictOpenTangentSpace U) φ :=
  not_isLocalIsometry_open_to_open_su2 (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 V U φ

/-- Global specialization: Lorentzian `SU2` admits no local isometry into 3D Minkowski space. -/
theorem not_isLocalIsometry_su2_minkowski3_global (φ : SU2 → EuclideanSpace ℝ (Fin 3)) :
    ¬ su2LorentzianMetric.IsLocalIsometry minkowskiMetric3 φ :=
  not_isLocalIsometry_su2_of_constantSectionalCurvature (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 φ

/-- Global specialization: 3D Minkowski space admits no local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_minkowski3_su2_global (φ : EuclideanSpace ℝ (Fin 3) → SU2) :
    ¬ minkowskiMetric3.IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_of_constantSectionalCurvature_to_su2 (cov' := minkowski3LeviCivita)
    minkowskiMetric3.isLeviCivitaConnection_leviCivitaConnection 0
    sectionalCurvature_minkowskiMetric3 φ

/-! ### 2. General GRW Constant-Curvature Theorem (`dS₃` and `AdS₃`) -/

section GRWConstantCurvature

private def timeCoord (U : Opens ℝ) (t : U) (u₁ : TangentSpace 𝓘(ℝ, ℝ) t) : ℝ :=
  NormedSpace.fromTangentSpace t.1 (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) t u₁)

private lemma grw_mdiffAt_div (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
    (hf_pos : ∀ t : U, 0 < f t) {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF]
    {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
    {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] (p : U × F) :
    MDiffAt (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) p :=
  ((((contMDiff_timeDeriv hf).comp contMDiff_fst).div₀ (hf.comp contMDiff_fst)
    fun q ↦ (hf_pos q.1).ne') p).mdifferentiableAt (by simp)

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {JF : ModelWithCorners ℝ EF HF}
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)]

omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_mvfderiv_vert_fst (U : Opens ℝ) (h : U → ℝ)
    (W : Π y : F, TangentSpace JF y) (p : U × F) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ h q.1) p
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W p) = 0 := by
  have hfst := mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ)) (J := JF) h p (prodVectorField 0 W p)
  simp only [Function.comp_def] at hfst
  rw [hfst, prodVectorField_fst, Pi.zero_apply, map_zero]

omit [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_mlieBracket_e_vert (U : Opens ℝ) (V : Π y : F, TangentSpace JF y)
    (hV : CMDiff ∞ (T% V)) (p : U × F) :
    mlieBracket (𝓘(ℝ, ℝ).prod JF) (grwUnitTimeField (JF := JF) U F)
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V) p = 0 := by
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JF (minSmoothness ℝ 2) F := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  rw [grwUnitTimeField_def]
  exact mlieBracket_prodVectorField_horizontal_vertical
    ((contMDiff_openRealUnitField U p.1).mdifferentiableAt (by simp))
    ((hV p.2).mdifferentiableAt (by simp))

omit [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_mlieBracket_vert_vert (U : Opens ℝ) (U_F V_F : Π y : F, TangentSpace JF y)
    (hU : CMDiff ∞ (T% U_F)) (hV : CMDiff ∞ (T% V_F)) (p : U × F) :
    mlieBracket (𝓘(ℝ, ℝ).prod JF)
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) U_F)
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V_F) p =
      prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) (mlieBracket JF U_F V_F) p := by
  let _ : IsManifold 𝓘(ℝ, ℝ) (minSmoothness ℝ 2) U := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold JF (minSmoothness ℝ 2) F := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact IsManifold.of_le (n := ∞) (by simp)
  have h0 : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) p.1).mdifferentiableAt one_ne_zero
  rw [mlieBracket_prodVectorField h0 h0 ((hU p.2).mdifferentiableAt (by simp))
    ((hV p.2).mdifferentiableAt (by simp)), mlieBracket_self]

omit [FiniteDimensional ℝ EF]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_inner_smooth (U : Opens ℝ)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (B W : Π y : F, TangentSpace JF y) (hB : CMDiff ∞ (T% B)) (hW : CMDiff ∞ (T% W)) :
    ContMDiff (𝓘(ℝ, ℝ).prod JF) 𝓘(ℝ) ∞ (fun q : U × F ↦ inner ℝ (B q.2) (W q.2)) := by
  simpa only [Function.comp_def, Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    hgF] using (contMDiff_metric_apply gF.toNondegenerateMetric hB hW).comp contMDiff_snd

private lemma grw_torsion_vert (U_F V_F : Π y : F, TangentSpace JF y)
    (hU : CMDiff ∞ (T% U_F)) (hV : CMDiff ∞ (T% V_F)) (y : F) :
    CovariantDerivative.leviCivitaConnection JF F V_F y (U_F y) -
      CovariantDerivative.leviCivitaConnection JF F U_F y (V_F y) = mlieBracket JF U_F V_F y := by
  let _ : IsManifold JF 2 F := IsManifold.of_le (n := ∞) (by simp)
  exact (CovariantDerivative.leviCivitaConnection JF F).torsion_eq_zero_iff.mp
    (torsion_leviCivitaConnection_eq_zero JF)
    ((hU y).mdifferentiableAt (by simp)) ((hV y).mdifferentiableAt (by simp))

omit [FiniteDimensional ℝ EF]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_mvfderiv_mul_inner (U : Opens ℝ)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w) {h : U → ℝ}
    (hh : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ h) (B W : Π y : F, TangentSpace JF y)
    (hB : CMDiff ∞ (T% B)) (hW : CMDiff ∞ (T% W)) (p : U × F)
    (v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ h q.1 * inner ℝ (B q.2) (W q.2)) p v =
      mvfderiv 𝓘(ℝ, ℝ) h p.1 (tangentSpaceProdEquiv p v).1 * inner ℝ (B p.2) (W p.2) +
        h p.1 * mvfderiv JF (fun y ↦ inner ℝ (B y) (W y)) p.2 (tangentSpaceProdEquiv p v).2 := by
  have h1 := (hh.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := JF)) p).mdifferentiableAt (by simp)
  have h2 := (grw_inner_smooth U gF hgF B W hB hW p).mdifferentiableAt (by simp)
  rw [show (fun q : U × F ↦ h q.1 * inner ℝ (B q.2) (W q.2)) =
    (h ∘ Prod.fst) * (fun q : U × F ↦ inner ℝ (B q.2) (W q.2)) from rfl, mvfderiv_mul h1 h2]
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, Function.comp_apply]
  have hsnd := mvfderiv_comp_snd_apply (I := 𝓘(ℝ, ℝ)) (J := JF) (fun y ↦ inner ℝ (B y) (W y)) p v
  simp only [Function.comp_def] at hsnd
  rw [mvfderiv_comp_fst_apply (I := 𝓘(ℝ, ℝ)) (J := JF) h p v, hsnd, tangentSpaceProdEquiv_apply]
  ring

section WithMetric

variable (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f)
  (hf_pos : ∀ t : U, 0 < f t)
  (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))

omit [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_nabla_e_e (q : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
      (grwUnitTimeField U F) q (grwUnitTimeField U F q) = 0 := by
  apply (tangentSpaceProdEquiv q).injective
  rw [leviCivitaConnection_grwUnitTimeField,
    show (tangentSpaceProdEquiv q (grwUnitTimeField (JF := JF) U F q)).2 = 0 from
      congr_arg Prod.snd (tangentSpaceProdEquiv_grwUnitTimeField U q), smul_zero, map_zero]; rfl

omit [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_nabla_e_vert (W : Π y : F, TangentSpace JF y) (q : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (grwUnitTimeField U F) q
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W q) =
      (timeDeriv U f q.1 / f q.1) •
        prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W q := by
  apply (tangentSpaceProdEquiv q).injective
  rw [leviCivitaConnection_grwUnitTimeField, map_smul, tangentSpaceProdEquiv_prodVectorField]
  exact Prod.ext (smul_zero _).symm rfl

private lemma grwWarpedMetric_leviCivita_vertical
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    {V : Π y : F, TangentSpace JF y} {p : U × F} (hV : MDiffAt (T% V) p.2)
    (u : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
    tangentSpaceProdEquiv p
        ((grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
          (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V) p u) =
      ((f p.1 * timeDeriv U f p.1 * inner ℝ (tangentSpaceProdEquiv p u).2 (V p.2)) •
          openRealUnitField U p.1,
        CovariantDerivative.leviCivitaConnection JF F V p.2 (tangentSpaceProdEquiv p u).2 +
          (timeDeriv U f p.1 / f p.1 * timeCoord U p.1 (tangentSpaceProdEquiv p u).1) • V p.2) := by
  set gw := grwWarpedMetric U f hf hf_pos gF
  set e := tangentSpaceProdEquiv (I := 𝓘(ℝ, ℝ)) (J := JF) p
  have h0₁ : MDiffAt (T% (0 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)) p.1 :=
    ((contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ))) p.1).mdifferentiableAt one_ne_zero
  have hX₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e u).1
  have hX₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e u).2
  have hmk (w : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
      prodVectorField (extend ℝ (e w).1 : Π t : U, TangentSpace 𝓘(ℝ, ℝ) t)
        (extend EF (e w).2 : Π y : F, TangentSpace JF y) p = w :=
    e.injective
      (by rw [tangentSpaceProdEquiv_prodVectorField, extend_apply_self, extend_apply_self])
  apply e.symm.injective; apply gw.injective_apply_mdifferentiableAt_vectorField p; ext Z hZ
  have hZ₁ := mdifferentiableAt_extend 𝓘(ℝ, ℝ) ℝ (V := TangentSpace 𝓘(ℝ, ℝ)) (e (Z p)).1
  have hZ₂ := mdifferentiableAt_extend JF EF (V := TangentSpace JF) (e (Z p)).2
  have hkos := gw.two_apply_leviCivitaConnection_eq_koszul
    (mdifferentiableAt_prodVectorField hX₁ hX₂) (mdifferentiableAt_prodVectorField h0₁ hV)
    (mdifferentiableAt_prodVectorField hZ₁ hZ₂)
  conv_rhs at hkos =>
    rw [show gw = grwWarpedMetric U f hf hf_pos gF from rfl, grwWarpedMetric_def,
      koszul_warpedNondegenerateMetric_prodVectorField (negTimeMetric U) hf
        (fun t ↦ (hf_pos t).ne') gF.toNondegenerateMetric hX₁ h0₁ hZ₁ hX₂ hV hZ₂]
  have hkos1 : (negTimeMetric U).koszul (extend ℝ (e u).1) 0 (extend ℝ (e (Z p)).1) p.1 = 0 := by
    rw [← (negTimeMetric U).two_apply_leviCivitaConnection_eq_koszul hX₁ h0₁ hZ₁,
      (negTimeMetric U).leviCivitaConnection.isCovariantDerivativeOnUniv.zero]; simp
  have hkos2 : gF.toNondegenerateMetric.koszul (extend EF (e u).2) V (extend EF (e (Z p)).2) p.2 =
      2 * inner ℝ (CovariantDerivative.leviCivitaConnection JF F V p.2 (e u).2) (e (Z p)).2 := by
    rw [← gF.toNondegenerateMetric.two_apply_leviCivitaConnection_eq_koszul hX₂ hV hZ₂,
      gF.toNondegenerateMetric.leviCivitaConnection_apply_eq_of_apply_eq_inner
        (fun _ _ _ ↦ by simp [hgF]) hV, extend_apply_self, extend_apply_self,
      Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF]
  rw [hkos1, hkos2, hmk u, hmk (Z p), extend_apply_self, extend_apply_self, extend_apply_self,
    extend_apply_self] at hkos
  simp only [Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_apply, hgF, zero_add,
    mvfderiv_openReal_eq_mul_timeDeriv, Pi.zero_apply, map_zero, zero_mul] at hkos
  dsimp only; rw [e.symm_apply_apply]
  let rhsVec := e.symm
    (((f p.1 * timeDeriv U f p.1 * inner ℝ (e u).2 (V p.2)) • openRealUnitField U p.1),
      CovariantDerivative.leviCivitaConnection JF F V p.2 (e u).2 +
        (timeDeriv U f p.1 / f p.1 * timeCoord U p.1 (e u).1) • V p.2)
  change gw p (gw.leviCivitaConnection (prodVectorField 0 V) p u) (Z p) = gw p rhsVec (Z p)
  have hrhs : gw p rhsVec (Z p) =
      -(f p.1 * timeDeriv U f p.1 * inner ℝ (e u).2 (V p.2)) * timeCoord U p.1 (e (Z p)).1 +
        f p.1 ^ 2 * (inner ℝ (CovariantDerivative.leviCivitaConnection JF F V p.2 (e u).2)
            (e (Z p)).2 +
          timeDeriv U f p.1 / f p.1 * timeCoord U p.1 (e u).1 * inner ℝ (V p.2) (e (Z p)).2) := by
    rw [show gw = grwWarpedMetric U f hf hf_pos gF from rfl, grwWarpedMetric_apply,
      show tangentSpaceProdEquiv p rhsVec = e rhsVec from rfl, e.apply_symm_apply, hgF]
    have hev_neg : -(NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1
        ((f p.1 * timeDeriv U f p.1 * inner ℝ (e u).2 (V p.2)) • openRealUnitField U p.1)) *
        NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv (I := 𝓘(ℝ, ℝ)) p.1 (e (Z p)).1)) =
        -(f p.1 * timeDeriv U f p.1 * inner ℝ (e u).2 (V p.2)) * timeCoord U p.1 (e (Z p)).1 := by
      rw [map_smul, map_smul, smul_eq_mul, fromTangentSpace_openRealUnitField, mul_one, ← neg_mul]
      rfl
    rw [hev_neg, inner_add_left, inner_smul_left]; simp only [RCLike.conj_to_real]; ring
  rw [hrhs]
  have hmul_div : f p.1 ^ 2 * (timeDeriv U f p.1 / f p.1 * timeCoord U p.1 (e u).1 *
      inner ℝ (V p.2) (e (Z p)).2) =
      f p.1 * (timeCoord U p.1 (e u).1 * timeDeriv U f p.1 * inner ℝ (V p.2) (e (Z p)).2) := by
    field_simp [(hf_pos p.1).ne']
  have hcomb : 2 * gw p (gw.leviCivitaConnection (prodVectorField 0 V) p u) (Z p) =
      2 * (-(f p.1 * timeDeriv U f p.1 * inner ℝ (e u).2 (V p.2)) * timeCoord U p.1 (e (Z p)).1 +
        f p.1 ^ 2 * (inner ℝ (CovariantDerivative.leviCivitaConnection JF F V p.2 (e u).2)
            (e (Z p)).2 +
          timeDeriv U f p.1 / f p.1 * timeCoord U p.1 (e u).1 * inner ℝ (V p.2) (e (Z p)).2)) := by
    rw [hkos, mul_add (f p.1 ^ 2), hmul_div]; dsimp only [timeCoord]; ring
  linarith

include hf hf_pos in
omit [FiniteDimensional ℝ EF] [IsManifold JF ∞ F]
  [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_mvfderiv_div_e (p : U × F) :
    mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) p
        (grwUnitTimeField (JF := JF) U F p) =
      timeDeriv U (timeDeriv U f) p.1 / f p.1 - (timeDeriv U f p.1 / f p.1) ^ 2 := by
  let lam₁ : U → ℝ := fun t ↦ timeDeriv U f t / f t
  have hlam₁ : MDiffAt lam₁ p.1 :=
    (((contMDiff_timeDeriv hf).div₀ hf fun t ↦ (hf_pos t).ne') p.1).mdifferentiableAt (by simp)
  rw [grwUnitTimeField_def, show (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) =
    lam₁ ∘ Prod.fst from rfl, mvfderiv_comp_fst_apply, prodVectorField_fst]
  have hmul : timeDeriv U f = lam₁ * f := funext fun t ↦ (div_mul_cancel₀ _ (hf_pos t).ne').symm
  have hprod := congr_arg (fun φ ↦ φ (openRealUnitField U p.1))
    (mvfderiv_mul (I := 𝓘(ℝ, ℝ)) hlam₁ ((hf p.1).mdifferentiableAt (by simp)))
  rw [← hmul] at hprod
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ← timeDeriv_def] at hprod
  rw [← timeDeriv_def]
  dsimp only [lam₁] at hprod; field_simp [(hf_pos p.1).ne'] at hprod ⊢; linarith

private lemma grw_nabla_vert_vert_eq
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (B W : Π y : F, TangentSpace JF y) (hW : CMDiff ∞ (T% W)) (q : U × F) :
    (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W) q
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) B q) =
      (f q.1 * timeDeriv U f q.1 * inner ℝ (B q.2) (W q.2)) • grwUnitTimeField U F q +
        prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y ↦ CovariantDerivative.leviCivitaConnection JF F W y (B y)) q := by
  apply (tangentSpaceProdEquiv q).injective
  rw [grwWarpedMetric_leviCivita_vertical U f hf hf_pos gF hgF
      ((hW q.2).mdifferentiableAt (by simp)), map_add, map_smul,
    tangentSpaceProdEquiv_grwUnitTimeField, tangentSpaceProdEquiv_prodVectorField,
    tangentSpaceProdEquiv_prodVectorField]
  simp only [Pi.zero_apply, timeCoord, map_zero, mul_zero, zero_smul, add_zero, zero_add,
    Prod.smul_mk, smul_zero, Prod.mk_add_mk]

private lemma grw_nabla_nabla_vert_vert
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (A B W_F : Π y : F, TangentSpace JF y) (hB : CMDiff ∞ (T% B)) (hW : CMDiff ∞ (T% W_F))
    (p : U × F) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection (fun q ↦ g.leviCivitaConnection
          (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W_F) q
          (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) B q)) p
        (prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) A p) =
      (f p.1 * timeDeriv U f p.1 * (mvfderiv JF (fun y ↦ inner ℝ (B y) (W_F y)) p.2 (A p.2) +
          inner ℝ (A p.2) (CovariantDerivative.leviCivitaConnection JF F W_F p.2 (B p.2)))) •
          grwUnitTimeField U F p +
        (timeDeriv U f p.1 ^ 2 * inner ℝ (B p.2) (W_F p.2)) •
          prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) A p +
        prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _)
          (fun y ↦ CovariantDerivative.leviCivitaConnection JF F
            (fun z ↦ CovariantDerivative.leviCivitaConnection JF F W_F z (B z)) y (A y)) p := by
  intro g _
  let vf (X : Π y : F, TangentSpace JF y) :=
    prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) X
  let gBW : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * inner ℝ (B q.2) (W_F q.2)
  have hgBW : MDiffAt gBW p :=
    ((((hf.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := JF))).mul
      ((contMDiff_timeDeriv hf).comp contMDiff_fst)).mul
      (grw_inner_smooth U gF hgF B W_F hB hW)) p).mdifferentiableAt (by simp)
  let nablaWB : Π y : F, TangentSpace JF y :=
    fun y ↦ CovariantDerivative.leviCivitaConnection JF F W_F y (B y)
  have hnablaWB : CMDiff ∞ (T% nablaWB) :=
    (CovariantDerivative.leviCivitaConnection JF F).contMDiff_apply hB (by simpa using hW)
  have hprod_nablaWB : CMDiff ∞ (T% (vf nablaWB)) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hnablaWB
  have hmv_gBW := grw_mvfderiv_mul_inner U gF hgF (hf.mul (contMDiff_timeDeriv hf)) B W_F hB hW p
    (vf A p)
  simp only [vf, tangentSpaceProdEquiv_prodVectorField, Pi.zero_apply, map_zero, zero_mul,
    zero_add] at hmv_gBW
  have hstep_B : (fun q ↦ g.leviCivitaConnection (vf W_F) q (vf B q)) =
      gBW • grwUnitTimeField U F + vf nablaWB :=
    funext fun q ↦ grw_nabla_vert_vert_eq U f hf hf_pos gF hgF B W_F hW q
  rw [hstep_B, g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      (hgBW.smul_section ((contMDiff_grwUnitTimeField (JF := JF) U (F := F) p).mdifferentiableAt
        (by simp))) ((hprod_nablaWB p).mdifferentiableAt (by simp)),
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((contMDiff_grwUnitTimeField (JF := JF) U (F := F) p).mdifferentiableAt (by simp))
      hgBW trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  change gBW p • (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection
        (grwUnitTimeField U F) p (vf A p) +
      mvfderiv (𝓘(ℝ, ℝ).prod JF) (fun q ↦ (f * timeDeriv U f) q.1 * inner ℝ (B q.2) (W_F q.2)) p
        (vf A p) • grwUnitTimeField U F p +
      (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection (vf nablaWB) p (vf A p) = _
  rw [grw_nabla_e_vert U f hf hf_pos gF A p, hmv_gBW,
    grw_nabla_vert_vert_eq U f hf hf_pos gF hgF A nablaWB hnablaWB p, smul_smul,
    show gBW p * (timeDeriv U f p.1 / f p.1) =
      timeDeriv U f p.1 ^ 2 * inner ℝ (B p.2) (W_F p.2) by
      dsimp only [gBW]; field_simp [(hf_pos p.1).ne']]
  dsimp only [Pi.mul_apply]; module

variable [T2Space F]

omit [RiemannianBundle (fun y : F ↦ TangentSpace JF y)]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grwWarpedMetric_curvatureTensor_e_u_e
    (V : Π y : F, TangentSpace JF y) (hV : CMDiff ∞ (T% V))
    (p : U × F) (κ : ℝ) (hf2 : timeDeriv U (timeDeriv U f) p.1 = κ * f p.1) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.curvatureTensor p (grwUnitTimeField U F p)
        (prodVectorField 0 V p) (grwUnitTimeField U F p) = κ • prodVectorField 0 V p := by
  intro g _
  set E₁ := grwUnitTimeField (JF := JF) U F
  set Y := prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V
  have hE₁ := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hY : CMDiff ∞ (T% Y) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hV
  rw [g.leviCivitaConnection.curvatureTensor_apply p hE₁ hY hE₁, curvatureOperator_apply]
  have hnabla_Y_E₁ : (fun q ↦ g.leviCivitaConnection E₁ q (Y q)) =
      (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) • Y :=
    funext (grw_nabla_e_vert U f hf hf_pos gF V)
  have hbr := grw_mlieBracket_e_vert U V hV p
  have hnabla_E₁_at_Y : g.leviCivitaConnection Y p (E₁ p) = (timeDeriv U f p.1 / f p.1) • Y p := by
    let _ : IsManifold (𝓘(ℝ, ℝ).prod JF) 2 (U × F) := IsManifold.of_le (n := ∞) (by simp)
    have htf := (g.leviCivitaConnection.torsion_eq_zero_iff.mp
      g.isLeviCivitaConnection_leviCivitaConnection.torsion)
      ((hE₁ p).mdifferentiableAt (by simp)) ((hY p).mdifferentiableAt (by simp))
    rw [hbr, sub_eq_zero] at htf
    simpa only [Pi.smul_apply'] using htf.trans (congrFun hnabla_Y_E₁ p)
  have hterm2 : g.leviCivitaConnection
      (fun q ↦ g.leviCivitaConnection E₁ q (E₁ q)) p (Y p) = 0 := by
    rw [show (fun q ↦ g.leviCivitaConnection E₁ q (E₁ q)) = 0 from
      funext (grw_nabla_e_e U f hf hf_pos gF),
      g.leviCivitaConnection.isCovariantDerivativeOnUniv.zero]; simp
  rw [hterm2, hbr, map_zero, sub_zero, sub_zero, hnabla_Y_E₁,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hY p).mdifferentiableAt (by simp)) (grw_mdiffAt_div U f hf hf_pos p) trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [hnabla_E₁_at_Y, grw_mvfderiv_div_e U f hf hf_pos p, hf2,
    mul_div_cancel_right₀ _ (hf_pos p.1).ne', smul_smul, ← add_smul]
  congr 1; ring

private lemma grwWarpedMetric_curvatureTensor_e_u_v
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (V W : Π y : F, TangentSpace JF y) (hV : CMDiff ∞ (T% V)) (hW : CMDiff ∞ (T% W))
    (p : U × F) (κ : ℝ) (hf2 : timeDeriv U (timeDeriv U f) p.1 = κ * f p.1) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.curvatureTensor p (grwUnitTimeField U F p)
        (prodVectorField 0 V p) (prodVectorField 0 W p) =
      (κ * f p.1 ^ 2 * inner ℝ (V p.2) (W p.2)) • grwUnitTimeField U F p := by
  intro g _
  let vf (Z : Π y : F, TangentSpace JF y) :=
    prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) Z
  set E₁ := grwUnitTimeField (JF := JF) U F; set Y₁ := vf V; set Y₂ := vf W
  have hE₁ := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hY₁ : CMDiff ∞ (T% Y₁) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hV
  have hY₂ : CMDiff ∞ (T% Y₂) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hW
  rw [g.leviCivitaConnection.curvatureTensor_apply p hE₁ hY₁ hY₂, curvatureOperator_apply]
  let nablaVW : Π y : F, TangentSpace JF y :=
    fun y ↦ CovariantDerivative.leviCivitaConnection JF F W y (V y)
  have hnablaVW : CMDiff ∞ (T% nablaVW) :=
    (CovariantDerivative.leviCivitaConnection JF F).contMDiff_apply hV (by simpa using hW)
  let c₀ : U × F → ℝ := fun q ↦ f q.1 * timeDeriv U f q.1 * inner ℝ (V q.2) (W q.2)
  have hc₀_diff : MDiffAt c₀ p :=
    ((((hf.comp (contMDiff_fst (I := 𝓘(ℝ, ℝ)) (J := JF))).mul
      ((contMDiff_timeDeriv hf).comp contMDiff_fst)).mul
      (grw_inner_smooth U gF hgF V W hV hW)) p).mdifferentiableAt (by simp)
  have h2_eq : (fun q ↦ g.leviCivitaConnection Y₂ q (Y₁ q)) = c₀ • E₁ + vf nablaVW :=
    funext fun q ↦ grw_nabla_vert_vert_eq U f hf hf_pos gF hgF V W hW q
  have hvert_e (Z : Π y : F, TangentSpace JF y) (hZ : CMDiff ∞ (T% Z)) (q : U × F) :
      g.leviCivitaConnection (vf Z) q (grwUnitTimeField U F q) =
        (timeDeriv U f q.1 / f q.1) • vf Z q := by
    apply (tangentSpaceProdEquiv q).injective
    rw [show g = grwWarpedMetric U f hf hf_pos gF from rfl,
      grwWarpedMetric_leviCivita_vertical U f hf hf_pos gF hgF
        ((hZ q.2).mdifferentiableAt (by simp))]
    simp only [vf, tangentSpaceProdEquiv_grwUnitTimeField, inner_zero_left, mul_zero, zero_smul,
      map_zero, zero_add, timeCoord, fromTangentSpace_openRealUnitField, mul_one, map_smul,
      tangentSpaceProdEquiv_prodVectorField, Prod.smul_mk, Pi.zero_apply, smul_zero]
  have h1_eq : (fun q ↦ g.leviCivitaConnection Y₂ q (E₁ q)) =
      (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) • Y₂ := funext (hvert_e W hW)
  have hE₁_prod : CMDiff ∞ (T% (vf nablaVW)) :=
    contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hnablaVW
  have hmv_c₀ := grw_mvfderiv_mul_inner U gF hgF (hf.mul (contMDiff_timeDeriv hf)) V W hV hW p
    (E₁ p)
  simp only [E₁, tangentSpaceProdEquiv_grwUnitTimeField, map_zero, mul_zero, add_zero] at hmv_c₀
  have hprod := congr_arg (fun φ ↦ φ (openRealUnitField U p.1)) (mvfderiv_mul (I := 𝓘(ℝ, ℝ))
    ((hf p.1).mdifferentiableAt (by simp))
    (((contMDiff_timeDeriv hf) p.1).mdifferentiableAt (by simp)))
  simp only [add_apply, Pi.smul_apply, FunLike.coe_smul, smul_eq_mul, ← timeDeriv_def] at hprod
  rw [← timeDeriv_def, hprod] at hmv_c₀
  rw [h2_eq, h1_eq, grw_mlieBracket_e_vert U V hV p, map_zero, sub_zero,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.add
      ((hc₀_diff.smul_section ((hE₁ p).mdifferentiableAt (by simp))))
      ((hE₁_prod p).mdifferentiableAt (by simp)),
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hE₁ p).mdifferentiableAt (by simp)) hc₀_diff trivial,
    g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
      ((hY₂ p).mdifferentiableAt (by simp)) (grw_mdiffAt_div U f hf hf_pos p) trivial]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, g, E₁, Y₁, Y₂, vf,
    grw_nabla_e_e U f hf hf_pos gF p, smul_zero, zero_add, add_zero,
    grw_mvfderiv_vert_fst U (fun t ↦ timeDeriv U f t / f t) V p, zero_smul]
  rw [show c₀ = fun q ↦ (f * timeDeriv U f) q.1 * inner ℝ (V q.2) (W q.2) from rfl, hmv_c₀,
    hvert_e nablaVW hnablaVW p, grw_nabla_vert_vert_eq U f hf hf_pos gF hgF V W hW p,
    smul_add, smul_smul]
  have hdiv : timeDeriv U f p.1 / f p.1 * (f p.1 * timeDeriv U f p.1 * inner ℝ (V p.2) (W p.2)) =
      timeDeriv U f p.1 ^ 2 * inner ℝ (V p.2) (W p.2) := by field_simp [(hf_pos p.1).ne']
  rw [hf2, hdiv]
  have hcoef : (f p.1 * (κ * f p.1) + timeDeriv U f p.1 * timeDeriv U f p.1) *
      inner ℝ (V p.2) (W p.2) - timeDeriv U f p.1 ^ 2 * inner ℝ (V p.2) (W p.2) =
      κ * f p.1 ^ 2 * inner ℝ (V p.2) (W p.2) := by ring
  dsimp only [vf, nablaVW]; rw [← hcoef, sub_smul]; abel

private lemma grwWarpedMetric_curvatureTensor_u_v_e
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (U_F V_F : Π y : F, TangentSpace JF y)
    (hU : CMDiff ∞ (T% U_F)) (hV : CMDiff ∞ (T% V_F)) (p : U × F) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.curvatureTensor p (prodVectorField 0 U_F p)
        (prodVectorField 0 V_F p) (grwUnitTimeField U F p) = 0 := by
  intro g _
  let vf (W : Π y : F, TangentSpace JF y) :=
    prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  set E₁ := grwUnitTimeField (JF := JF) U F; set X := vf U_F; set Y := vf V_F
  have hE₁ := contMDiff_grwUnitTimeField (JF := JF) U (F := F)
  have hX : CMDiff ∞ (T% X) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hU
  have hY : CMDiff ∞ (T% Y) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hV
  rw [g.leviCivitaConnection.curvatureTensor_apply p hX hY hE₁, curvatureOperator_apply]
  have hnabla_E₁ (W : Π y : F, TangentSpace JF y) :
      (fun q ↦ g.leviCivitaConnection E₁ q (vf W q)) =
        (fun q : U × F ↦ timeDeriv U f q.1 / f q.1) • vf W :=
    funext (grw_nabla_e_vert U f hf hf_pos gF W)
  have hnabla_br : g.leviCivitaConnection E₁ p (mlieBracket (𝓘(ℝ, ℝ).prod JF) X Y p) =
      (timeDeriv U f p.1 / f p.1) • vf (mlieBracket JF U_F V_F) p := by
    rw [grw_mlieBracket_vert_vert U U_F V_F hU hV p]
    exact grw_nabla_e_vert U f hf hf_pos gF (mlieBracket JF U_F V_F) p
  have hstep (A B : Π y : F, TangentSpace JF y) (hB : CMDiff ∞ (T% B)) :
      g.leviCivitaConnection ((fun q : U × F ↦ timeDeriv U f q.1 / f q.1) • vf B) p (vf A p) =
        (timeDeriv U f p.1 ^ 2 * inner ℝ (A p.2) (B p.2)) • E₁ p +
          (timeDeriv U f p.1 / f p.1) •
            vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F B y (A y)) p := by
    have hB_prod : CMDiff ∞ (T% (vf B)) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hB
    rw [g.leviCivitaConnection.isCovariantDerivativeOnUniv.leibniz
        ((hB_prod p).mdifferentiableAt (by simp)) (grw_mdiffAt_div U f hf hf_pos p) trivial]
    simp only [vf, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      grw_mvfderiv_vert_fst U (fun t ↦ timeDeriv U f t / f t) A p, zero_smul, add_zero]
    rw [show g = grwWarpedMetric U f hf hf_pos gF from rfl,
      grw_nabla_vert_vert_eq U f hf hf_pos gF hgF A B hB p, smul_add, smul_smul]
    congr 2; field_simp [(hf_pos p.1).ne']
  rw [hnabla_E₁ V_F, hnabla_E₁ U_F, hstep U_F V_F hV, hstep V_F U_F hU, hnabla_br]
  have hsub_prod :
      vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F V_F y (U_F y)) p -
        vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F U_F y (V_F y)) p =
      vf (mlieBracket JF U_F V_F) p := by
    apply (tangentSpaceProdEquiv p).injective
    rw [map_sub, tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField,
      tangentSpaceProdEquiv_prodVectorField, Prod.mk_sub_mk, sub_self,
      grw_torsion_vert U_F V_F hU hV p.2]; rfl
  rw [real_inner_comm (U_F p.2) (V_F p.2)]
  calc _ = (timeDeriv U f p.1 / f p.1) •
          (vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F V_F y (U_F y)) p -
           vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F U_F y (V_F y)) p -
           vf (mlieBracket JF U_F V_F) p) := by module
    _ = 0 := by rw [hsub_prod, sub_self, smul_zero]

private lemma grwWarpedMetric_curvatureTensor_u_v_w
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (U_F V_F W_F : Π y : F, TangentSpace JF y)
    (hU : CMDiff ∞ (T% U_F)) (hV : CMDiff ∞ (T% V_F)) (hW : CMDiff ∞ (T% W_F))
    (p : U × F) (kF κ : ℝ)
    (hRF : ∀ u v w : TangentSpace JF p.2,
      (CovariantDerivative.leviCivitaConnection JF F).curvatureTensor p.2 u v w =
        kF • (inner ℝ v w • u - inner ℝ u w • v))
    (hkF2 : kF + timeDeriv U f p.1 ^ 2 = κ * f p.1 ^ 2) :
    let g := grwWarpedMetric U f hf hf_pos gF
    let _ : ContMDiffCovariantDerivative g.leviCivitaConnection ∞ :=
      g.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl
    g.leviCivitaConnection.curvatureTensor p (prodVectorField 0 U_F p)
        (prodVectorField 0 V_F p) (prodVectorField 0 W_F p) =
      (κ * f p.1 ^ 2) •
        (inner ℝ (V_F p.2) (W_F p.2) • prodVectorField 0 U_F p -
          inner ℝ (U_F p.2) (W_F p.2) • prodVectorField 0 V_F p) := by
  intro g _
  let vf (W : Π y : F, TangentSpace JF y) :=
    prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) W
  set E₁ := grwUnitTimeField (JF := JF) U F; set X := vf U_F; set Y := vf V_F; set Z := vf W_F
  have hX : CMDiff ∞ (T% X) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hU
  have hY : CMDiff ∞ (T% Y) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hV
  have hZ : CMDiff ∞ (T% Z) := contMDiff_prodVectorField (contMDiff_zeroSection ℝ _) hW
  rw [g.leviCivitaConnection.curvatureTensor_apply p hX hY hZ, curvatureOperator_apply]
  have hnabla_br : g.leviCivitaConnection Z p (mlieBracket (𝓘(ℝ, ℝ).prod JF) X Y p) =
      (f p.1 * timeDeriv U f p.1 * inner ℝ (mlieBracket JF U_F V_F p.2) (W_F p.2)) • E₁ p +
        vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F W_F y (mlieBracket JF U_F V_F y))
          p := by
    rw [grw_mlieBracket_vert_vert U U_F V_F hU hV p]
    exact grw_nabla_vert_vert_eq U f hf hf_pos gF hgF (mlieBracket JF U_F V_F) W_F hW p
  rw [show g = grwWarpedMetric U f hf hf_pos gF from rfl,
    grw_nabla_nabla_vert_vert U f hf hf_pos gF hgF U_F V_F W_F hV hW p,
    grw_nabla_nabla_vert_vert U f hf hf_pos gF hgF V_F U_F W_F hU hW p, hnabla_br]
  have hm_F := isMetricCompatible_leviCivitaConnection (I := JF) (M := F)
  have hm1 := hm_F.mvfderiv_inner_eq U_F ((hV p.2).mdifferentiableAt (by simp))
    ((hW p.2).mdifferentiableAt (by simp))
  have hm2 := hm_F.mvfderiv_inner_eq V_F ((hU p.2).mdifferentiableAt (by simp))
    ((hW p.2).mdifferentiableAt (by simp))
  dsimp only at hm1 hm2
  have hE₁_zero := congrArg (fun r : ℝ ↦ r • E₁ p) (show f p.1 * timeDeriv U f p.1 * (mvfderiv JF
      (fun y ↦ inner ℝ (V_F y) (W_F y)) p.2 (U_F p.2) + inner ℝ (U_F p.2)
      (CovariantDerivative.leviCivitaConnection JF F W_F p.2 (V_F p.2))) - f p.1 * timeDeriv U f p.1
      * (mvfderiv JF (fun y ↦ inner ℝ (U_F y) (W_F y)) p.2 (V_F p.2) + inner ℝ (V_F p.2)
      (CovariantDerivative.leviCivitaConnection JF F W_F p.2 (U_F p.2))) - f p.1 * timeDeriv U f p.1
      * inner ℝ (mlieBracket JF U_F V_F p.2) (W_F p.2) = (0 : ℝ) by
    rw [hm1, hm2, ← grw_torsion_vert U_F V_F hU hV p.2, inner_sub_left]; ring)
  simp only [sub_smul, zero_smul] at hE₁_zero
  have hRF_app := hRF (U_F p.2) (V_F p.2) (W_F p.2)
  rw [(CovariantDerivative.leviCivitaConnection JF F).curvatureTensor_apply p.2 hU hV hW,
    curvatureOperator_apply] at hRF_app
  have hvert_comb :
      vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F
          (fun z ↦ CovariantDerivative.leviCivitaConnection JF F W_F z (V_F z)) y (U_F y)) p -
        vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F
          (fun z ↦ CovariantDerivative.leviCivitaConnection JF F W_F z (U_F z)) y (V_F y)) p -
        vf (fun y ↦ CovariantDerivative.leviCivitaConnection JF F W_F y (mlieBracket JF U_F V_F y))
          p = kF • (inner ℝ (V_F p.2) (W_F p.2) • X p - inner ℝ (U_F p.2) (W_F p.2) • Y p) := by
    apply (tangentSpaceProdEquiv p).injective
    simp only [X, Y, vf, map_sub, map_smul, tangentSpaceProdEquiv_prodVectorField]
    exact Prod.ext (by simp) (by simp [hRF_app])
  have hsplit : ∀ (e1 a1 b1 e2 a2 b2 e3 b3 : TangentSpace (𝓘(ℝ, ℝ).prod JF) p),
      (e1 + a1 + b1) - (e2 + a2 + b2) - (e3 + b3) =
        (e1 - e2 - e3) + (b1 - b2 - b3) + (a1 - a2) := fun _ _ _ _ _ _ _ _ ↦ by module
  rw [hsplit, hE₁_zero, zero_add, hvert_comb,
    show prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) U_F p = X p from rfl,
    show prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) V_F p = Y p from rfl,
    mul_smul, mul_smul, ← smul_sub, ← add_smul, hkF2]

end WithMetric

/-- **Constant-curvature GRW spacetime criterion**: if the spatial fibre `(F, gF)` has constant
curvature tensor `kF` and `f` satisfies `f'' = κ f` and `kF + (f')² = κ f²`, then `(U × F,
grwWarpedMetric U f hf hf_pos gF)` has constant sectional curvature `κ` on every non-degenerate
2-plane. -/
theorem grwWarpedMetric_sectionalCurvature_eq_const [T2Space F]
    (U : Opens ℝ) (f : U → ℝ) (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w)
    (kF κ : ℝ)
    (hRF : ∀ (y : F) (u v w : TangentSpace JF y),
      (CovariantDerivative.leviCivitaConnection JF F).curvatureTensor y u v w =
        kF • (inner ℝ v w • u - inner ℝ u w • v))
    (hf2 : ∀ t : U, timeDeriv U (timeDeriv U f) t = κ * f t)
    (hkF2 : ∀ t : U, kF + timeDeriv U f t ^ 2 = κ * f t ^ 2)
    {cov : CovariantDerivative (𝓘(ℝ, ℝ).prod JF) (ℝ × EF)
      (fun p : U × F ↦ TangentSpace (𝓘(ℝ, ℝ).prod JF) p)}
    [ContMDiffCovariantDerivative cov ∞]
    (hcov : cov = (grwWarpedMetric U f hf hf_pos gF).leviCivitaConnection)
    (p : U × F) (u v : TangentSpace (𝓘(ℝ, ℝ).prod JF) p)
    (hnd : (grwWarpedMetric U f hf hf_pos gF).IsNonDegeneratePlane p u v) :
    (grwWarpedMetric U f hf hf_pos gF).sectionalCurvature cov p u v = κ := by
  subst hcov; set g := grwWarpedMetric U f hf hf_pos gF
  let vf (X : Π y : F, TangentSpace JF y) :=
    prodVectorField (0 : Π _ : U, TangentSpace 𝓘(ℝ, ℝ) _) X
  refine g.sectionalCurvature_eq_of_curvatureTensor g.leviCivitaConnection p κ (fun w a b ↦ ?_) hnd
  have decomp (x : TangentSpace (𝓘(ℝ, ℝ).prod JF) p) :
      ∃ (c : ℝ) (X_F : Π y : F, TangentSpace JF y), CMDiff ∞ (T% X_F) ∧
        x = c • grwUnitTimeField (JF := JF) U F p + vf X_F p := by
    obtain ⟨X_F, hX_F, hX_Fp⟩ := exists_contMDiff_section_eq JF EF ∞ (tangentSpaceProdEquiv p x).2
    refine ⟨timeCoord U p.1 (tangentSpaceProdEquiv p x).1, X_F, hX_F,
      (tangentSpaceProdEquiv p).injective ?_⟩
    rw [map_add, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      tangentSpaceProdEquiv_prodVectorField, hX_Fp]
    exact Prod.ext
      (by dsimp only [timeCoord]; simpa only [Prod.fst_add, Prod.smul_fst, Pi.zero_apply,
        add_zero] using eq_smul_openRealUnitField U p.1 (tangentSpaceProdEquiv p x).1)
      (by simp)
  obtain ⟨c₁, W_F, hW_F, hw_eq⟩ := decomp w; obtain ⟨c₂, A_F, hA_F, ha_eq⟩ := decomp a
  obtain ⟨c₃, B_F, hB_F, hb_eq⟩ := decomp b; set E₁ := grwUnitTimeField (JF := JF) U F p
  set U₁ := vf W_F p; set U₃ := vf B_F p
  have hR_u1_e_e : g.leviCivitaConnection.curvatureTensor p U₁ E₁ E₁ = -(κ • U₁) := by
    rw [g.leviCivitaConnection.curvatureTensor_antisymm p U₁ E₁, LinearMap.neg_apply,
      grwWarpedMetric_curvatureTensor_e_u_e U f hf hf_pos gF W_F hW_F p κ (hf2 p.1)]
  have hR_u1_e_u3 : g.leviCivitaConnection.curvatureTensor p U₁ E₁ U₃ =
      -((κ * f p.1 ^ 2 * inner ℝ (W_F p.2) (B_F p.2)) • E₁) := by
    rw [g.leviCivitaConnection.curvatureTensor_antisymm p U₁ E₁, LinearMap.neg_apply,
      grwWarpedMetric_curvatureTensor_e_u_v U f hf hf_pos gF hgF W_F B_F hW_F hB_F p κ (hf2 p.1)]
  have hg_pair {X₁ X₂ : Π y : F, TangentSpace JF y} (d₁ d₂ : ℝ) :
      g p (d₁ • E₁ + vf X₁ p) (d₂ • E₁ + vf X₂ p) =
        -(d₁ * d₂) + f p.1 ^ 2 * inner ℝ (X₁ p.2) (X₂ p.2) := by
    rw [show g = grwWarpedMetric U f hf hf_pos gF from rfl, grwWarpedMetric_apply, map_add, map_add,
      map_smul, map_smul, tangentSpaceProdEquiv_grwUnitTimeField,
      tangentSpaceProdEquiv_prodVectorField, tangentSpaceProdEquiv_prodVectorField, hgF]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.zero_apply,
      smul_zero, zero_add, add_zero]
    have h0 (d : ℝ) : NormedSpace.fromTangentSpace p.1.1 (tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, ℝ)) p.1 (d • openRealUnitField U p.1)) = d := by
      rw [map_smul, map_smul, smul_eq_mul, fromTangentSpace_openRealUnitField, mul_one]
    rw [h0 d₁, h0 d₂]
  rw [show g p a b = -(c₂ * c₃) + f p.1 ^ 2 * inner ℝ (A_F p.2) (B_F p.2) by
      rw [ha_eq, hb_eq]; exact hg_pair c₂ c₃,
    show g p w b = -(c₁ * c₃) + f p.1 ^ 2 * inner ℝ (W_F p.2) (B_F p.2) by
      rw [hw_eq, hb_eq]; exact hg_pair c₁ c₃]
  conv_lhs => rw [hw_eq, ha_eq, hb_eq]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  rw [show g.leviCivitaConnection.curvatureTensor p E₁ E₁ E₁ = 0 from by simp,
    show g.leviCivitaConnection.curvatureTensor p E₁ E₁ U₃ = 0 from by simp,
    grwWarpedMetric_curvatureTensor_e_u_e U f hf hf_pos gF A_F hA_F p κ (hf2 p.1), hR_u1_e_e,
    grwWarpedMetric_curvatureTensor_e_u_v U f hf hf_pos gF hgF A_F B_F hA_F hB_F p κ (hf2 p.1),
    hR_u1_e_u3, grwWarpedMetric_curvatureTensor_u_v_e U f hf hf_pos gF hgF W_F A_F hW_F hA_F p,
    grwWarpedMetric_curvatureTensor_u_v_w U f hf hf_pos gF hgF W_F A_F B_F hW_F hA_F hB_F p
    kF κ (hRF p.2) (hkF2 p.1), hw_eq, ha_eq]; module

omit [FiniteDimensional ℝ EF]
  [IsContMDiffRiemannianBundle JF ∞ EF (fun y : F ↦ TangentSpace JF y)] in
private lemma grw_exists_isNonDegeneratePlane [Nontrivial EF] (U : Opens ℝ) (f : U → ℝ)
    (hf : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ f) (hf_pos : ∀ t : U, 0 < f t)
    (gF : ContMDiffRiemannianMetric JF ∞ EF (fun y : F ↦ TangentSpace JF y))
    (hgF : ∀ (y : F) (v w : TangentSpace JF y), gF.inner y v w = inner ℝ v w) (p : U × F) :
    ∃ u v, (grwWarpedMetric U f hf hf_pos gF).IsNonDegeneratePlane p u v := by
  obtain ⟨w, hw⟩ := exists_ne (0 : EF)
  let w' : TangentSpace JF p.2 := w
  refine ⟨grwUnitTimeField (JF := JF) U F p, (tangentSpaceProdEquiv p).symm (0, w'), ?_⟩
  simp only [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def, grwWarpedMetric_apply,
    tangentSpaceProdEquiv_grwUnitTimeField, ContinuousLinearEquiv.apply_symm_apply,
    fromTangentSpace_openRealUnitField, map_zero, mul_zero, neg_zero, add_zero, zero_add, mul_one,
    hgF]
  have hw2 : 0 < inner ℝ w' w' := real_inner_self_pos.mpr hw
  nlinarith [sq_pos_of_pos (hf_pos p.1)]

end GRWConstantCurvature

/-! ### 3. 3D de Sitter Space (`dS₃ = ℝ ×_{cosh t} S²`) and Anti-de Sitter Space (`AdS₃`) -/

section DeSitterAndAntiDeSitter

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma deSitter3_cosh_pos (t : (⊤ : Opens ℝ)) : 0 < Real.cosh t.1 := Real.cosh_pos t.1
private lemma contMDiff_deSitter3_cosh :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : (⊤ : Opens ℝ) ↦ Real.cosh t.1) :=
  Real.contDiff_cosh.contMDiff.comp (contMDiff_subtype_val (n := ∞))

/-- 3D de Sitter space $dS_3 = \mathbb{R} \times_{\cosh t} S^2$ as a smooth Lorentzian manifold of
signature `(2, 1)` and constant sectional curvature `+1`. -/
abbrev DeSitter3 : Type := (⊤ : Opens ℝ) × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Nonemptiness instance for 3D de Sitter space `DeSitter3`. -/
scoped instance instNonemptyDeSitter3 : Nonempty DeSitter3 :=
  ⟨⟨⟨0, trivial⟩, ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩⟩⟩

/-- The smooth de Sitter metric $-dt^2 + \cosh^2(t)\,g_{S^2}$ on `DeSitter3`. -/
def deSitter3Metric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (M := DeSitter3) :=
  grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.cosh t.1) contMDiff_deSitter3_cosh deSitter3_cosh_pos
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞) le_top)

/-- Levi-Civita covariant derivative of `deSitter3Metric`. -/
def deSitter3LeviCivita : CovariantDerivative (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × EuclideanSpace ℝ (Fin 2))
    (fun p : DeSitter3 ↦ TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p) :=
  deSitter3Metric.leviCivitaConnection

/-- Smoothness instance for `deSitter3LeviCivita`. -/
scoped instance instContMDiffCovariantDerivativeDeSitter3 :
    ContMDiffCovariantDerivative deSitter3LeviCivita ∞ :=
  deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative le_rfl

/-- `deSitter3Metric` is a Lorentzian metric of spatial dimension `2` (signature `(2, 1)`). -/
theorem isLorentzianMetric_deSitter3 : IsLorentzianMetric 2 deSitter3Metric := by
  have h := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) (fun t ↦ Real.cosh t.1)
    contMDiff_deSitter3_cosh deSitter3_cosh_pos
    ((TauCeti.sphereRoundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).ofLE (m := ∞) le_top)
  rwa [finrank_euclideanSpace_fin] at h

/-- Every non-degenerate 2-plane in 3D de Sitter space `deSitter3Metric` has sectional curvature
`+1`. -/
theorem sectionalCurvature_deSitter3 (p : DeSitter3)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p)
    (hnd : deSitter3Metric.IsNonDegeneratePlane p u v) :
    deSitter3Metric.sectionalCurvature deSitter3LeviCivita p u v = 1 := by
  have ht1 : timeDeriv (⊤ : Opens ℝ) (fun t : (⊤ : Opens ℝ) ↦ Real.cosh t.1) =
      fun t ↦ Real.sinh t.1 := funext fun t ↦ by
    simpa [Function.comp_def, Real.deriv_cosh] using
      timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (Real.differentiableAt_cosh (x := t.1))
  have ht2 (t : (⊤ : Opens ℝ)) : timeDeriv (⊤ : Opens ℝ) (timeDeriv (⊤ : Opens ℝ)
      (fun s : (⊤ : Opens ℝ) ↦ Real.cosh s.1)) t = 1 * Real.cosh t.1 := by
    rw [ht1]; simpa [Function.comp_def, Real.deriv_sinh] using
      timeDeriv_comp_subtypeVal (⊤ : Opens ℝ) (Real.differentiableAt_sinh (x := t.1))
  have hkf (t : (⊤ : Opens ℝ)) : (1 : ℝ) + timeDeriv (⊤ : Opens ℝ)
      (fun s : (⊤ : Opens ℝ) ↦ Real.cosh s.1) t ^ 2 = 1 * Real.cosh t.1 ^ 2 := by
    rw [ht1]; linarith [Real.cosh_sq_sub_sinh_sq t.1]
  exact grwWarpedMetric_sectionalCurvature_eq_const (⊤ : Opens ℝ) (fun t ↦ Real.cosh t.1)
    contMDiff_deSitter3_cosh deSitter3_cosh_pos _
    (fun y a b ↦ by rw [ContMDiffRiemannianMetric.ofLE_inner, TauCeti.sphereRoundMetric_inner,
      TauCeti.inner_tangentSpace_sphere]) 1 1
    (fun y a b c ↦ by simp [TauCeti.curvatureTensor_sphere]) ht2 hkf
    (cov := deSitter3LeviCivita) rfl p u v hnd

/-- Every point of `DeSitter3` admits a non-degenerate tangent 2-plane. -/
theorem exists_isNonDegeneratePlane_deSitter3 (p : DeSitter3) :
    ∃ u v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) p, deSitter3Metric.IsNonDegeneratePlane p u v :=
  grw_exists_isNonDegeneratePlane (⊤ : Opens ℝ) (fun t ↦ Real.cosh t.1) contMDiff_deSitter3_cosh
    deSitter3_cosh_pos _ (fun y a b ↦ by rw [ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.sphereRoundMetric_inner, TauCeti.inner_tangentSpace_sphere]) p

/-- No nonempty open `U ⊆ SU2` admits a local isometry into `DeSitter3`. -/
theorem not_isLocalIsometry_su2_deSitter3 (U : Opens SU2) [Nonempty U] (φ : U → DeSitter3) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry deSitter3Metric φ :=
  not_isLocalIsometry_open_su2_of_constantSectionalCurvature (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 U φ

/-- No nonempty open `V ⊆ DeSitter3` admits a local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_deSitter3_su2 (V : Opens DeSitter3) [Nonempty V] (φ : V → SU2) :
    ¬ (deSitter3Metric.restrictOpenTangentSpace V).IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2 (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 V φ

/-- No nonempty open `U ⊆ SU2` admits a local isometry into an open `V ⊆ DeSitter3`. -/
theorem not_isLocalIsometry_su2_deSitter3_open (U : Opens SU2) [Nonempty U] (V : Opens DeSitter3)
    (φ : U → V) : ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry
      (deSitter3Metric.restrictOpenTangentSpace V) φ :=
  not_isLocalIsometry_open_su2_to_open (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 U V φ

/-- No nonempty open `V ⊆ DeSitter3` admits a local isometry into an open `U ⊆ SU2`. -/
theorem not_isLocalIsometry_deSitter3_su2_open (V : Opens DeSitter3) [Nonempty V] (U : Opens SU2)
    (φ : V → U) : ¬ (deSitter3Metric.restrictOpenTangentSpace V).IsLocalIsometry
      (su2LorentzianMetric.restrictOpenTangentSpace U) φ :=
  not_isLocalIsometry_open_to_open_su2 (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 V U φ

/-- Global specialization: Lorentzian `SU2` admits no local isometry into 3D de Sitter space. -/
theorem not_isLocalIsometry_su2_deSitter3_global (φ : SU2 → DeSitter3) :
    ¬ su2LorentzianMetric.IsLocalIsometry deSitter3Metric φ :=
  not_isLocalIsometry_su2_of_constantSectionalCurvature (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 φ

/-- Global specialization: 3D de Sitter space admits no local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_deSitter3_su2_global (φ : DeSitter3 → SU2) :
    ¬ deSitter3Metric.IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_of_constantSectionalCurvature_to_su2 (cov' := deSitter3LeviCivita)
    deSitter3Metric.isLeviCivitaConnection_leviCivitaConnection 1 sectionalCurvature_deSitter3 φ

/-- Open time interval $(-\pi/2, \pi/2)$ on which $\cos t > 0$ for the GRW anti-de Sitter
spacetime chart $(-\pi/2, \pi/2) \times_{\cos t} \mathbb{H}^2$. -/
def adsTimeInterval : Opens ℝ := ⟨Set.Ioo (-(Real.pi / 2)) (Real.pi / 2), isOpen_Ioo⟩

/-- 3D anti-de Sitter GRW chart $(-\pi/2, \pi/2) \times_{\cos t} \mathbb{H}^2$ of signature
`(2, 1)` and constant sectional curvature `-1`. -/
abbrev AntiDeSitter3GRW : Type := adsTimeInterval × TauCeti.UpperHalfSpace ℝ

/-- Nonemptiness instance for 3D anti-de Sitter GRW chart `AntiDeSitter3GRW`. -/
scoped instance instNonemptyAntiDeSitter3GRW : Nonempty AntiDeSitter3GRW :=
  ⟨⟨⟨0, by constructor <;> linarith [Real.pi_pos]⟩,
    TauCeti.UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) one_pos⟩⟩

private lemma antiDeSitter3GRW_cos_pos (t : adsTimeInterval) : 0 < Real.cos t.1 :=
  Real.cos_pos_of_mem_Ioo t.2
private lemma contMDiff_antiDeSitter3GRW_cos :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ (fun t : adsTimeInterval ↦ Real.cos t.1) :=
  Real.contDiff_cos.contMDiff.comp (contMDiff_subtype_val (n := ∞))

/-- The smooth anti-de Sitter GRW metric $-dt^2 + \cos^2(t)\,g_{\mathbb{H}^2}$ on
`AntiDeSitter3GRW`. -/
def antiDeSitter3GRWMetric : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) (M := AntiDeSitter3GRW) :=
  grwWarpedMetric adsTimeInterval (fun t ↦ Real.cos t.1) contMDiff_antiDeSitter3GRW_cos
    antiDeSitter3GRW_cos_pos
    ((TauCeti.UpperHalfSpace.riemannianMetric (E := ℝ)).ofLE (m := ∞) le_top)

/-- Levi-Civita covariant derivative of `antiDeSitter3GRWMetric`. -/
def antiDeSitter3GRWLeviCivita :
    CovariantDerivative (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) (ℝ × WithLp 2 (ℝ × ℝ))
      (fun p : AntiDeSitter3GRW ↦ TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) p) :=
  antiDeSitter3GRWMetric.leviCivitaConnection

/-- Smoothness instance for `antiDeSitter3GRWLeviCivita`. -/
scoped instance instContMDiffCovariantDerivativeAntiDeSitter3GRW :
    ContMDiffCovariantDerivative antiDeSitter3GRWLeviCivita ∞ :=
  antiDeSitter3GRWMetric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

/-- `antiDeSitter3GRWMetric` is a Lorentzian metric of spatial dimension `2`
(signature `(2, 1)`). -/
theorem isLorentzianMetric_antiDeSitter3GRW : IsLorentzianMetric 2 antiDeSitter3GRWMetric := by
  have h := isLorentzianMetric_grwWarpedMetric adsTimeInterval (fun t ↦ Real.cos t.1)
    contMDiff_antiDeSitter3GRW_cos antiDeSitter3GRW_cos_pos
    ((TauCeti.UpperHalfSpace.riemannianMetric (E := ℝ)).ofLE (m := ∞) le_top)
  rwa [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self] at h

/-- Every non-degenerate 2-plane in `antiDeSitter3GRWMetric` has sectional curvature `-1`. -/
theorem sectionalCurvature_antiDeSitter3GRW (p : AntiDeSitter3GRW)
    (u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) p)
    (hnd : antiDeSitter3GRWMetric.IsNonDegeneratePlane p u v) :
    antiDeSitter3GRWMetric.sectionalCurvature antiDeSitter3GRWLeviCivita p u v = -1 := by
  have ht1 : timeDeriv adsTimeInterval (fun t : adsTimeInterval ↦ Real.cos t.1) =
      fun t ↦ -Real.sin t.1 := funext fun t ↦ by
    simpa [Function.comp_def, Real.deriv_cos] using
      timeDeriv_comp_subtypeVal adsTimeInterval (Real.differentiableAt_cos (x := t.1))
  have ht2 (t : adsTimeInterval) : timeDeriv adsTimeInterval (timeDeriv adsTimeInterval
      (fun s : adsTimeInterval ↦ Real.cos s.1)) t = (-1 : ℝ) * Real.cos t.1 := by
    rw [ht1, show (fun s : adsTimeInterval ↦ -Real.sin s.1) = (-Real.sin) ∘ Subtype.val from rfl,
      timeDeriv_comp_subtypeVal adsTimeInterval (Real.differentiableAt_sin (x := t.1)).neg,
      show deriv (-Real.sin) t.1 = -Real.cos t.1 from by simp [(Real.hasDerivAt_sin t.1).neg.deriv]]
    ring
  have hkf (t : adsTimeInterval) : (-1 : ℝ) + timeDeriv adsTimeInterval
      (fun s : adsTimeInterval ↦ Real.cos s.1) t ^ 2 = (-1 : ℝ) * Real.cos t.1 ^ 2 := by
    rw [ht1]; linarith [Real.sin_sq_add_cos_sq t.1]
  exact grwWarpedMetric_sectionalCurvature_eq_const adsTimeInterval (fun t ↦ Real.cos t.1)
    contMDiff_antiDeSitter3GRW_cos antiDeSitter3GRW_cos_pos _
    (fun y a b ↦ by rw [ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.UpperHalfSpace.riemannianMetric_inner, TauCeti.UpperHalfSpace.inner_def]) (-1) (-1)
    (fun y a b c ↦ TauCeti.UpperHalfSpace.curvatureTensor_eq y a b c) ht2 hkf
    (cov := antiDeSitter3GRWLeviCivita) rfl p u v hnd

/-- Every point of `AntiDeSitter3GRW` admits a non-degenerate tangent 2-plane. -/
theorem exists_isNonDegeneratePlane_antiDeSitter3GRW (p : AntiDeSitter3GRW) :
    ∃ u v : TangentSpace (𝓘(ℝ, ℝ).prod 𝓘(ℝ, WithLp 2 (ℝ × ℝ))) p,
      antiDeSitter3GRWMetric.IsNonDegeneratePlane p u v :=
  grw_exists_isNonDegeneratePlane adsTimeInterval (fun t ↦ Real.cos t.1)
    contMDiff_antiDeSitter3GRW_cos antiDeSitter3GRW_cos_pos _
    (fun y a b ↦ by rw [ContMDiffRiemannianMetric.ofLE_inner,
      TauCeti.UpperHalfSpace.riemannianMetric_inner, TauCeti.UpperHalfSpace.inner_def]) p

/-- No nonempty open `U ⊆ SU2` admits a local isometry into `AntiDeSitter3GRW`. -/
theorem not_isLocalIsometry_su2_antiDeSitter3GRW (U : Opens SU2) [Nonempty U]
    (φ : U → AntiDeSitter3GRW) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry antiDeSitter3GRWMetric φ :=
  not_isLocalIsometry_open_su2_of_constantSectionalCurvature (cov' := antiDeSitter3GRWLeviCivita)
    antiDeSitter3GRWMetric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3GRW U φ

/-- No nonempty open `V ⊆ AntiDeSitter3GRW` admits a local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_antiDeSitter3GRW_su2 (V : Opens AntiDeSitter3GRW) [Nonempty V]
    (φ : V → SU2) :
    ¬ (antiDeSitter3GRWMetric.restrictOpenTangentSpace V).IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2 (cov' := antiDeSitter3GRWLeviCivita)
    antiDeSitter3GRWMetric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3GRW V φ

end DeSitterAndAntiDeSitter

/-! ### 4. Global 3D Anti-de Sitter Space (`AdS₃ ≅ SL(2, ℝ)`) -/

section GlobalAntiDeSitter3

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- Global 3D anti-de Sitter space $\mathrm{AdS}_3$, realized as the Lie group
$\mathrm{SL}(2, \mathbb{R})$ (`Matrix.SpecialLinearGroup (Fin 2) ℝ`) equipped with its
bi-invariant Lorentzian Killing metric $\frac{1}{2}\mathrm{tr}(XY)$ of signature `(2, 1)` and
constant sectional curvature `-1` (isometric to the quadric
$\{x \in \mathbb{R}^{2,2} \mid -x_0^2 - x_1^2 + x_2^2 + x_3^2 = -1\}$). -/
abbrev AntiDeSitter3 : Type := Matrix.SpecialLinearGroup (Fin 2) ℝ

/-- Nonemptiness instance for global 3D anti-de Sitter space `AntiDeSitter3`. -/
scoped instance instNonemptyAntiDeSitter3 : Nonempty AntiDeSitter3 := ⟨1⟩

private def sl2Equiv :
    GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 ≃ₗ⁅ℝ⁆
      RestrictScalars ℝ ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ))
      (n := ∞) (by simp) (1 : AntiDeSitter3))).symm.trans
    (Matrix.SpecialLinearGroup.lieAlgebraLieEquiv (Fin 2) ℝ)

private def sl2Mat
    (u : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((RestrictScalars.addEquiv ℝ ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (sl2Equiv u) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)

private lemma sl2Mat_add
    (u v : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2Mat (u + v) = sl2Mat u + sl2Mat v := by simp [sl2Mat]

private lemma sl2Mat_smul (c : ℝ)
    (u : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2Mat (c • u) = c • sl2Mat u :=
  have h : sl2Equiv (c • u) = c • sl2Equiv u := sl2Equiv.toLinearEquiv.map_smul c u
  by simp only [sl2Mat, h]; rfl

private lemma sl2Mat_lie
    (u v : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2Mat ⁅u, v⁆ = sl2Mat u * sl2Mat v - sl2Mat v * sl2Mat u := by
  simp only [sl2Mat, LieEquiv.map_lie]; rfl

private lemma sl2Mat_injective : Function.Injective sl2Mat := fun _ _ h ↦
  sl2Equiv.injective ((RestrictScalars.addEquiv ℝ ℝ _).injective (Subtype.ext h))

private lemma sl2Mat_zero : sl2Mat 0 = 0 := by rw [← zero_smul ℝ (0 : _), sl2Mat_smul, zero_smul]

private lemma sl2Mat_trace
    (u : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    Matrix.trace (sl2Mat u) = 0 :=
  (LieAlgebra.SpecialLinear.mem_sl_iff).1
    (RestrictScalars.addEquiv ℝ ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) (sl2Equiv u)).2

private lemma sl2Mat_surjective (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : Matrix.trace M = 0) :
    ∃ u, sl2Mat u = M :=
  ⟨sl2Equiv.symm ((RestrictScalars.addEquiv ℝ ℝ _).symm
    ⟨M, (LieAlgebra.SpecialLinear.mem_sl_iff).2 hM⟩), by simp [sl2Mat]⟩

private def sl2LorBilin :
    TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) (1 : AntiDeSitter3) →L[ℝ]
      TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) (1 : AntiDeSitter3) →L[ℝ] ℝ :=
  LinearMap.toContinuousBilinearMap (LinearMap.mk₂ ℝ
    (fun u v ↦ (1 / 2 : ℝ) * Matrix.trace (sl2Mat u * sl2Mat v))
    (fun _ _ _ ↦ by simp only [sl2Mat_add, Matrix.add_mul, Matrix.trace_add]; ring)
    (fun _ _ _ ↦ by simp only [sl2Mat_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp only [sl2Mat_add, Matrix.mul_add, Matrix.trace_add]; ring)
    (fun _ _ _ ↦ by simp only [sl2Mat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring))

private lemma sl2LorBilin_apply
    (u v : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2LorBilin u v = (1 / 2 : ℝ) * Matrix.trace (sl2Mat u * sl2Mat v) := rfl

private lemma sl2LorBilin_symm
    (u v : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2LorBilin u v = sl2LorBilin v u := by
  rw [sl2LorBilin_apply, sl2LorBilin_apply, Matrix.trace_mul_comm]

private lemma sl2LorBilin_nondegenerate
    (u : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3)
    (hu : ∀ v, sl2LorBilin u v = 0) : u = 0 := by
  have htr : ∀ M : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace M = 0 →
      Matrix.trace (sl2Mat u * M) = 0 := fun M hM ↦ by
    obtain ⟨v, rfl⟩ := sl2Mat_surjective M hM
    have := hu v; rw [sl2LorBilin_apply] at this; linarith
  have h1 := htr (Matrix.of ![![1, 0], ![0, -1]]) (by simp [Matrix.trace, Matrix.diag])
  have h2 := htr (Matrix.of ![![0, 1], ![1, 0]]) (by simp [Matrix.trace, Matrix.diag])
  have h3 := htr (Matrix.of ![![0, -1], ![1, 0]]) (by simp [Matrix.trace, Matrix.diag])
  have ht0 := sl2Mat_trace u
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 h2 h3 ht0
  exact sl2Mat_injective
    ((by ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith : sl2Mat u = 0).trans
      sl2Mat_zero.symm)

private lemma sl2LorBilin_ad_invariant
    (u v w : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    sl2LorBilin ⁅u, v⁆ w + sl2LorBilin v ⁅u, w⁆ = 0 := by
  simp only [sl2LorBilin_apply, sl2Mat_lie, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (sl2Mat v) (sl2Mat u * sl2Mat w),
    Matrix.trace_mul_comm (sl2Mat v) (sl2Mat w * sl2Mat u),
    ← Matrix.mul_assoc (sl2Mat u) (sl2Mat v) (sl2Mat w),
    Matrix.trace_mul_comm (sl2Mat u * sl2Mat v) (sl2Mat w)]
  simp only [Matrix.mul_assoc]; ring

private lemma sl2LorBilin_curvature_identity
    (a b : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    (1 / 4 : ℝ) * sl2LorBilin ⁅a, b⁆ ⁅a, b⁆ =
      -(sl2LorBilin a a * sl2LorBilin b b - sl2LorBilin a b ^ 2) := by
  have ha := sl2Mat_trace a; have hb := sl2Mat_trace b
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ha hb
  simp only [sl2LorBilin_apply, sl2Mat_lie, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.sub_apply, Matrix.mul_apply]
  have ha11 : sl2Mat a 1 1 = -sl2Mat a 0 0 := by linarith
  have hb11 : sl2Mat b 1 1 = -sl2Mat b 0 0 := by linarith
  rw [ha11, hb11]; ring

private def leftTransInv (x : AntiDeSitter3)
    (v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) x) :
    GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 :=
  mfderiv 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
    𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) (x⁻¹ * ·) x v

/-- The bi-invariant Lorentzian metric $\frac{1}{2}\mathrm{tr}((A^{-1} dA)^2)$ of
signature `(2, 1)` and constant sectional curvature `-1` on global 3D anti-de Sitter space
`AntiDeSitter3 = SL(2, ℝ)`. -/
def antiDeSitter3Metric : ContMDiffNondegenerateMetric
    (I := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)) (M := AntiDeSitter3) where
  toContMDiffSection :=
    ⟨TauCeti.leftInvariantBilinearForm sl2LorBilin,
      TauCeti.contMDiff_leftInvariantBilinearForm (m := ∞) (n := ω) (by simp) sl2LorBilin⟩
  symm x := ⟨fun u v ↦ by
    change TauCeti.leftInvariantBilinearForm sl2LorBilin x u v =
      TauCeti.leftInvariantBilinearForm sl2LorBilin x v u
    rw [TauCeti.leftInvariantBilinearForm_apply, TauCeti.leftInvariantBilinearForm_apply]
    exact sl2LorBilin_symm (leftTransInv x u) (leftTransInv x v)⟩
  nondegenerate x := by
    have hsep : (TauCeti.leftInvariantBilinearForm sl2LorBilin x).toBilinForm.SeparatingLeft := by
      intro u hu; apply TauCeti.mfderiv_inv_mul_injective x; rw [map_zero]
      refine sl2LorBilin_nondegenerate _ fun b ↦ ?_
      have := hu (mulInvariantVectorField b x)
      change TauCeti.leftInvariantBilinearForm sl2LorBilin x u (mulInvariantVectorField b x) = 0
        at this
      rwa [TauCeti.leftInvariantBilinearForm_apply,
        TauCeti.mfderiv_inv_mul_mulInvariantVectorField] at this
    exact ⟨hsep, fun u hu ↦ hsep u fun v ↦ by
      have hv := hu v
      change TauCeti.leftInvariantBilinearForm sl2LorBilin x v u = 0 at hv
      change TauCeti.leftInvariantBilinearForm sl2LorBilin x u v = 0
      rw [TauCeti.leftInvariantBilinearForm_apply] at hv ⊢
      exact (sl2LorBilin_symm (leftTransInv x u) (leftTransInv x v)).trans hv⟩

private lemma antiDeSitter3Metric_apply (x : AntiDeSitter3)
    (u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) x) :
    antiDeSitter3Metric x u v = sl2LorBilin (leftTransInv x u) (leftTransInv x v) := by
  rw [antiDeSitter3Metric]; exact TauCeti.leftInvariantBilinearForm_apply sl2LorBilin x u v

private lemma antiDeSitter3Metric_mulInvariantVectorField (x : AntiDeSitter3)
    (a b : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    antiDeSitter3Metric x (mulInvariantVectorField a x) (mulInvariantVectorField b x) =
      sl2LorBilin a b := by
  rw [antiDeSitter3Metric_apply]
  change sl2LorBilin (mfderiv _ _ (x⁻¹ * ·) x (mulInvariantVectorField a x))
    (mfderiv _ _ (x⁻¹ * ·) x (mulInvariantVectorField b x)) = sl2LorBilin a b
  rw [TauCeti.mfderiv_inv_mul_mulInvariantVectorField,
    TauCeti.mfderiv_inv_mul_mulInvariantVectorField]

/-- Levi-Civita covariant derivative of `antiDeSitter3Metric`. -/
def antiDeSitter3LeviCivita :
    CovariantDerivative 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
      (fun p : AntiDeSitter3 ↦
        TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) p) :=
  antiDeSitter3Metric.leviCivitaConnection

/-- Smoothness instance for `antiDeSitter3LeviCivita`. -/
scoped instance instContMDiffCovariantDerivativeAntiDeSitter3 :
    ContMDiffCovariantDerivative antiDeSitter3LeviCivita ∞ :=
  antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

private def adsQ₀ : QuadraticForm ℝ ((ℝ × ℝ) × ℝ) :=
  ((QuadraticMap.sq (R := ℝ)).prod (QuadraticMap.sq (R := ℝ))).prod (-(QuadraticMap.sq (R := ℝ)))

private def adsInvMat (p : (ℝ × ℝ) × ℝ) : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  ⟨(![![p.1.1, p.1.2 - p.2], ![p.1.2 + p.2, -p.1.1]] : Matrix (Fin 2) (Fin 2) ℝ),
    (LieAlgebra.SpecialLinear.mem_sl_iff).2 (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])⟩

private def adsToCoord :
    GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 ≃ₗ[ℝ]
      ((ℝ × ℝ) × ℝ) where
  toFun u := ((sl2Mat u 0 0, (sl2Mat u 0 1 + sl2Mat u 1 0) / 2), (sl2Mat u 1 0 - sl2Mat u 0 1) / 2)
  invFun p := sl2Equiv.symm ((RestrictScalars.addEquiv ℝ ℝ _).symm (adsInvMat p))
  map_add' u v := by rw [sl2Mat_add]; ext <;> simp <;> ring
  map_smul' c u := by rw [sl2Mat_smul]; ext <;> simp <;> ring
  left_inv u := by
    apply sl2Mat_injective
    have ht := sl2Mat_trace u
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
    have hs (p : (ℝ × ℝ) × ℝ) :
        sl2Mat (sl2Equiv.symm ((RestrictScalars.addEquiv ℝ ℝ _).symm (adsInvMat p))) =
          (adsInvMat p : Matrix (Fin 2) (Fin 2) ℝ) := by simp [sl2Mat]
    rw [hs]; ext i j; fin_cases i <;> fin_cases j <;> simp [adsInvMat] <;> linarith
  right_inv p := by
    simp only [sl2Mat, LieEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, adsInvMat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ext <;> ring

private lemma adsQ₀_adsToCoord
    (u : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3) :
    adsQ₀ (adsToCoord u) = sl2LorBilin u u := by
  have ht := sl2Mat_trace u
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] at ht
  change adsQ₀ ((sl2Mat u 0 0, (sl2Mat u 0 1 + sl2Mat u 1 0) / 2),
    (sl2Mat u 1 0 - sl2Mat u 0 1) / 2) = (1 / 2 : ℝ) * Matrix.trace (sl2Mat u * sl2Mat u)
  simp only [adsQ₀, QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply,
    Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
  have h11 : sl2Mat u 1 1 = -sl2Mat u 0 0 := by linarith
  rw [h11]; ring

private lemma sig_sl2LorBilin :
    sigPos sl2LorBilin.toBilinForm.toQuadraticMap = 2 ∧
      sigNeg sl2LorBilin.toBilinForm.toQuadraticMap = 1 := by
  let e₀ : sl2LorBilin.toBilinForm.toQuadraticMap.IsometryEquiv adsQ₀ :=
    { toLinearEquiv := adsToCoord, map_app' := fun u ↦ adsQ₀_adsToCoord u }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd := ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp
    fun _ hr ↦ mul_self_pos.mpr hr)
  have hpos1 : sigPos Qsq = 1 := by
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq
      (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hpd.2)
    rw [hpd.1, Module.finrank_self] at hsum; omega
  exact ⟨by dsimp only [adsQ₀] at e₀; rw [QuadraticMap.Equivalent.sigPos_eq ⟨e₀⟩,
      QuadraticForm.sigPos_prod, QuadraticForm.sigPos_prod, sigPos_neg, hpos1, hpd.1],
    by dsimp only [adsQ₀] at e₀; rw [QuadraticMap.Equivalent.sigNeg_eq ⟨e₀⟩,
      QuadraticForm.sigNeg_prod, QuadraticForm.sigNeg_prod, sigNeg_neg, hpos1, hpd.1]⟩

/-- `antiDeSitter3Metric` is a Lorentzian metric of spatial dimension `2` (signature `(2, 1)`). -/
theorem isLorentzianMetric_antiDeSitter3 : IsLorentzianMetric 2 antiDeSitter3Metric := by
  rw [isLorentzianMetric_iff]; intro x
  let L_x : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) x ≃ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 :=
    { toFun := leftTransInv x, invFun := fun u ↦ mulInvariantVectorField u x
      left_inv := fun v ↦ TauCeti.mulInvariantVectorField_mfderiv_inv_mul v
      right_inv := fun u ↦ TauCeti.mfderiv_inv_mul_mulInvariantVectorField u x
      map_add' := map_add _, map_smul' := map_smul _ }
  let e_x : (antiDeSitter3Metric x).toBilinForm.toQuadraticMap.IsometryEquiv
      sl2LorBilin.toBilinForm.toQuadraticMap :=
    { toLinearEquiv := L_x, map_app' := fun v ↦ (antiDeSitter3Metric_apply x v v).symm }
  obtain ⟨hp, hn⟩ := sig_sl2LorBilin
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨e_x⟩, hp])
    (by rw [ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨e_x⟩, hn])

private def sl2NablaAlg :
    GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 →ₗ[ℝ]
      GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3 where
  toFun a :=
    { toFun := fun b ↦ (1 / 2 : ℝ) • ⁅a, b⁆
      map_add' := fun b₁ b₂ ↦ by rw [lie_add, smul_add]
      map_smul' := fun c b ↦ by rw [lie_smul, smul_comm]; rfl }
  map_add' a₁ a₂ := by ext b; simp [add_lie, smul_add]
  map_smul' c a := by ext b; dsimp; rw [smul_lie, smul_comm]

private lemma ads_eq_of_metric_mulInvariant (x : AntiDeSitter3)
    {u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) x}
    (h : ∀ c : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3,
      antiDeSitter3Metric x u (mulInvariantVectorField c x) =
        antiDeSitter3Metric x v (mulInvariantVectorField c x)) : u = v := by
  rw [← sub_eq_zero]; refine (antiDeSitter3Metric.nondegenerate x).1 _ fun w ↦ ?_
  obtain ⟨c, rfl⟩ : ∃ c, mulInvariantVectorField c x = w :=
    ⟨_, TauCeti.mulInvariantVectorField_mfderiv_inv_mul w⟩
  change (antiDeSitter3Metric x (u - v)) (mulInvariantVectorField c x) = 0
  rw [map_sub, sub_apply, h c, sub_self]

private lemma antiDeSitter3_koszul_mulInvariant
    (a b c : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3)
    (x : AntiDeSitter3) :
    2 * antiDeSitter3Metric x (antiDeSitter3LeviCivita (mulInvariantVectorField b) x
      (mulInvariantVectorField a x)) (mulInvariantVectorField c x) = sl2LorBilin ⁅a, b⁆ c := by
  have hkos := antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection.two_apply_eq_koszul
    ((contMDiff_mulInvariantVectorField_infty a x).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField_infty b x).mdifferentiableAt (by simp))
    ((contMDiff_mulInvariantVectorField_infty c x).mdifferentiableAt (by simp))
  rw [ContMDiffNondegenerateMetric.koszul_apply, ← mulInvariantVector_mlieBracket a b,
    ← mulInvariantVector_mlieBracket a c, ← mulInvariantVector_mlieBracket b c] at hkos
  simp only [antiDeSitter3Metric_mulInvariantVectorField, mvfderiv_const, zero_apply,
    ← GroupLieAlgebra.bracket_def] at hkos
  have had1 := sl2LorBilin_ad_invariant a b c; have had2 := sl2LorBilin_ad_invariant b a c
  rw [(lie_skew b a).symm, map_neg, neg_apply, sl2LorBilin_symm a ⁅b, c⁆] at had2
  rw [sl2LorBilin_symm b ⁅a, c⁆] at had1
  dsimp only [antiDeSitter3LeviCivita]; linarith only [hkos, had1, had2]

private lemma antiDeSitter3LeviCivita_mulInvariantVectorField
    (a b : GroupLieAlgebra 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) AntiDeSitter3)
    (x : AntiDeSitter3) :
    antiDeSitter3LeviCivita (mulInvariantVectorField b) x (mulInvariantVectorField a x) =
      mulInvariantVectorField (sl2NablaAlg a b) x := by
  refine ads_eq_of_metric_mulInvariant x fun c ↦ mul_left_cancel₀ (two_ne_zero (α := ℝ)) ?_
  rw [antiDeSitter3_koszul_mulInvariant, antiDeSitter3Metric_mulInvariantVectorField]
  change sl2LorBilin ⁅a, b⁆ c = 2 * sl2LorBilin ((1 / 2 : ℝ) • ⁅a, b⁆) c
  rw [map_smul, smul_apply, smul_eq_mul]; ring

/-- Every non-degenerate 2-plane in global 3D anti-de Sitter space `AntiDeSitter3 = SL(2, ℝ)`
with `antiDeSitter3Metric` has sectional curvature `-1`. -/
theorem sectionalCurvature_antiDeSitter3 (p : AntiDeSitter3)
    (u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) p)
    (hnd : antiDeSitter3Metric.IsNonDegeneratePlane p u v) :
    antiDeSitter3Metric.sectionalCurvature antiDeSitter3LeviCivita p u v = -1 := by
  let I_ads := 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ)
  let a : GroupLieAlgebra I_ads AntiDeSitter3 := mfderiv I_ads I_ads (p⁻¹ * ·) p u
  let b : GroupLieAlgebra I_ads AntiDeSitter3 := mfderiv I_ads I_ads (p⁻¹ * ·) p v
  have hu : u = mulInvariantVectorField a p :=
    (TauCeti.mulInvariantVectorField_mfderiv_inv_mul u).symm
  have hv : v = mulInvariantVectorField b p :=
    (TauCeti.mulInvariantVectorField_mfderiv_inv_mul v).symm
  have hcurv := curvatureTensor_mulInvariantVectorField (cov := antiDeSitter3LeviCivita)
    sl2NablaAlg antiDeSitter3LeviCivita_mulInvariantVectorField a b b p
  have halg : sl2NablaAlg a (sl2NablaAlg b b) - sl2NablaAlg b (sl2NablaAlg a b) -
      sl2NablaAlg ⁅a, b⁆ b = -(1 / 4 : ℝ) • ⁅⁅a, b⁆, b⁆ := by
    change (1 / 2 : ℝ) • ⁅a, (1 / 2 : ℝ) • ⁅b, b⁆⁆ - (1 / 2 : ℝ) • ⁅b, (1 / 2 : ℝ) • ⁅a, b⁆⁆ -
      (1 / 2 : ℝ) • ⁅⁅a, b⁆, b⁆ = -(1 / 4 : ℝ) • ⁅⁅a, b⁆, b⁆
    have hsk : ⁅b, ⁅a, b⁆⁆ = -⁅⁅a, b⁆, b⁆ := (lie_skew _ _).symm
    rw [lie_self, smul_zero, lie_zero, smul_zero, zero_sub, lie_smul, hsk,
      smul_neg, smul_neg, neg_neg, sub_eq_add_neg, smul_smul]; module
  rw [halg] at hcurv
  have hnum : antiDeSitter3Metric p (antiDeSitter3LeviCivita.curvatureTensor p u v v) u =
      -(antiDeSitter3Metric.planeDisc p u v) := by
    rw [hu, hv, hcurv, mulInvariantVectorField_smul, Pi.smul_apply, map_smul, smul_apply,
      antiDeSitter3Metric_mulInvariantVectorField, smul_eq_mul,
      ContMDiffNondegenerateMetric.planeDisc_def, antiDeSitter3Metric_mulInvariantVectorField,
      antiDeSitter3Metric_mulInvariantVectorField, antiDeSitter3Metric_mulInvariantVectorField]
    have had := sl2LorBilin_ad_invariant b ⁅a, b⁆ a
    rw [(lie_skew b ⁅a, b⁆).symm, (lie_skew b a).symm, map_neg, neg_apply, map_neg] at had
    linarith only [had, sl2LorBilin_curvature_identity a b]
  rw [ContMDiffNondegenerateMetric.sectionalCurvature_def, hnum,
    neg_div, div_self ((ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff _ _ _ _).1 hnd)]

/-- Every point of global 3D anti-de Sitter space `AntiDeSitter3` admits a non-degenerate
tangent 2-plane. -/
theorem exists_isNonDegeneratePlane_antiDeSitter3 (p : AntiDeSitter3) :
    ∃ u v : TangentSpace 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℝ) p,
      antiDeSitter3Metric.IsNonDegeneratePlane p u v := by
  let a := adsToCoord.symm ((1, 0), 0); let b := adsToCoord.symm ((0, 0), 1)
  have haa : sl2LorBilin a a = 1 := by rw [← adsQ₀_adsToCoord a]; simp [a, adsQ₀]
  have hbb : sl2LorBilin b b = -1 := by rw [← adsQ₀_adsToCoord b]; simp [b, adsQ₀]
  have hab : sl2LorBilin a b = 0 := by
    have hsum : sl2LorBilin (a + b) (a + b) = 0 := by
      rw [← adsQ₀_adsToCoord (a + b), map_add]; simp [a, b, adsQ₀]
    have hsym := sl2LorBilin_symm a b
    simp only [map_add, add_apply] at hsum; linarith
  refine ⟨mulInvariantVectorField a p, mulInvariantVectorField b p, ?_⟩
  rw [ContMDiffNondegenerateMetric.isNonDegeneratePlane_iff,
    ContMDiffNondegenerateMetric.planeDisc_def, antiDeSitter3Metric_mulInvariantVectorField,
    antiDeSitter3Metric_mulInvariantVectorField, antiDeSitter3Metric_mulInvariantVectorField,
    haa, hbb, hab]
  norm_num

/-- No nonempty open `U ⊆ SU2` admits a local isometry into `AntiDeSitter3`. -/
theorem not_isLocalIsometry_su2_antiDeSitter3 (U : Opens SU2) [Nonempty U] (φ : U → AntiDeSitter3) :
    ¬ (su2LorentzianMetric.restrictOpenTangentSpace U).IsLocalIsometry antiDeSitter3Metric φ :=
  not_isLocalIsometry_open_su2_of_constantSectionalCurvature (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 U φ

/-- No nonempty open `V ⊆ AntiDeSitter3` admits a local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_antiDeSitter3_su2 (V : Opens AntiDeSitter3) [Nonempty V] (φ : V → SU2) :
    ¬ (antiDeSitter3Metric.restrictOpenTangentSpace V).IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_open_of_constantSectionalCurvature_to_su2 (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 V φ

/-- No nonempty open `U ⊆ SU2` admits a local isometry into an open `V ⊆ AntiDeSitter3`. -/
theorem not_isLocalIsometry_su2_antiDeSitter3_open (U : Opens SU2) [Nonempty U]
    (V : Opens AntiDeSitter3) (φ : U → V) : ¬ (su2LorentzianMetric.restrictOpenTangentSpace
      U).IsLocalIsometry (antiDeSitter3Metric.restrictOpenTangentSpace V) φ :=
  not_isLocalIsometry_open_su2_to_open (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 U V φ

/-- No nonempty open `V ⊆ AntiDeSitter3` admits a local isometry into an open `U ⊆ SU2`. -/
theorem not_isLocalIsometry_antiDeSitter3_su2_open (V : Opens AntiDeSitter3) [Nonempty V]
    (U : Opens SU2) (φ : V → U) : ¬ (antiDeSitter3Metric.restrictOpenTangentSpace
      V).IsLocalIsometry (su2LorentzianMetric.restrictOpenTangentSpace U) φ :=
  not_isLocalIsometry_open_to_open_su2 (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 V U φ

/-- Global specialization: Lorentzian `SU2` admits no local isometry into `AntiDeSitter3`. -/
theorem not_isLocalIsometry_su2_antiDeSitter3_global (φ : SU2 → AntiDeSitter3) :
    ¬ su2LorentzianMetric.IsLocalIsometry antiDeSitter3Metric φ :=
  not_isLocalIsometry_su2_of_constantSectionalCurvature (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 φ

/-- Global specialization: `AntiDeSitter3` admits no local isometry into Lorentzian `SU2`. -/
theorem not_isLocalIsometry_antiDeSitter3_su2_global (φ : AntiDeSitter3 → SU2) :
    ¬ antiDeSitter3Metric.IsLocalIsometry su2LorentzianMetric φ :=
  not_isLocalIsometry_of_constantSectionalCurvature_to_su2 (cov' := antiDeSitter3LeviCivita)
    antiDeSitter3Metric.isLeviCivitaConnection_leviCivitaConnection (-1)
    sectionalCurvature_antiDeSitter3 φ

end GlobalAntiDeSitter3

end Papers.arxiv_2607_11592

end
