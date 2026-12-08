module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Pino Carmona, "Cylindrical
   generalized Ricci solitons in three dimensions", arXiv:2606.03983,
   https://arxiv.org/abs/2606.03983. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.RicciSoliton
public import PaperLib.Geometry.DifferentialGeometry.ThreeFormContraction
public import TauCeti.Geometry.Manifold.DifferentialForm.LieDeriv

import PaperLib.Analysis.Calculus.DifferentialForm.AltAlgebra
import TauCeti.Analysis.InnerProductSpace.HodgeStar.Contraction
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Orientation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Bochner.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Frame.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.ContractedBianchi
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# Steady Gradient Generalized Ricci Solitons

Following Garcia-Fernandez and Streets (*Generalized Ricci Flow*, AMS University Lecture
Series 76, 2021, Definition 4.31 and Proposition 4.33), and building on the pointwise circular
contraction `Manifold.threeFormCircProd`, squared norm `Manifold.threeFormNormSq`, and
normal-frame differential identity in
`PaperLib.Geometry.DifferentialGeometry.ThreeFormContraction`, this module develops steady
gradient generalized Ricci solitons $(M, g, H, f)$ on smooth oriented Riemannian manifolds under
standard Lean axioms.

## Main declarations

- `Manifold.dilatonFunctional`, `Manifold.dilatonFunctional_def`: pointwise dilaton functional
  $-\Delta f + |\nabla f|^2 - |H|^2$.
- `Manifold.IsSteadyGradientGeneralizedRicciSoliton`,
  `Manifold.isSteadyGradientGeneralizedRicciSoliton_iff`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.isGradientRicciSoliton_of_zero`,
  `Manifold.isSteadyGradientGeneralizedRicciSoliton_zero_iff`: steady gradient generalized Ricci
  soliton predicate and its reduction to `TauCeti.Manifold.IsGradientRicciSoliton` at $H = 0$.
- `Manifold.IsSteadyGradientGeneralizedRicciSoliton.scalarCurvature_add_laplaceBeltrami`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.isClosed_codifferential_add_interior`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.codifferential_add_interior_eq_zero`: trace
  identity $\mathrm{Scal} + \Delta f = \frac{3}{2}|H|^2$, closedness of
  $d^* H + \iota_{\nabla f} H$, and vanishing on compact boundaryless manifolds.
- `Manifold.IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_inner`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_zero`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.dilaton_eq_const`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_zero_of_compactSpace`,
  `Manifold.IsSteadyGradientGeneralizedRicciSoliton.dilaton_eq_const_of_compactSpace`:
  differential identity and constancy of the dilaton functional.
- `Manifold.standardOrientationEuclideanSpace`,
  `Manifold.isSteadyGradientGeneralizedRicciSoliton_const_zero_euclideanSpace`,
  `Manifold.not_isSteadyGradientGeneralizedRicciSoliton_vol_euclideanSpace`: non-vacuity and
  sharpness witnesses on `EuclideanSpace ℝ (Fin 3)`.

## References

- M. Garcia-Fernandez and J. Streets, *Generalized Ricci Flow*, University Lecture Series 76,
  American Mathematical Society, 2021, Definition 4.31 and Proposition 4.33.
-/

public section

open Bundle FiberBundle MeasureTheory Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Manifold

open TauCeti.Manifold

/-! ### 1. Dilaton functional and steady gradient generalized Ricci solitons -/

section DilatonFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The **dilaton functional** $-\Delta f + |\nabla f|^2 - |H|^2$ of a smooth function
$f \in C^\infty(M)$ and smooth $3$-form $H \in \Omega^3(M)$ on a Riemannian manifold. -/
def dilatonFunctional (H : SmoothForm I M ℝ 3) (f : M → ℝ) (x : M) : ℝ :=
  -laplaceBeltrami I f x + ‖mgradient I f x‖ ^ 2 - threeFormNormSq I H x

/-- Definitional unfolding of `Manifold.dilatonFunctional`. -/
theorem dilatonFunctional_def (H : SmoothForm I M ℝ 3) (f : M → ℝ) (x : M) :
    dilatonFunctional H f x =
      -laplaceBeltrami I f x + ‖mgradient I f x‖ ^ 2 - threeFormNormSq I H x :=
  dilatonFunctional.eq_def ..

end DilatonFunctional

section GeneralizedSoliton

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- A **steady gradient generalized Ricci soliton** $(M, g, H, f)$ on an oriented Riemannian
manifold of dimension $m = 2 + 1 + l \ge 3$ consists of a closed smooth $3$-form
$H \in \Omega^3(M)$ ($dH = 0$) and a smooth dilaton function $f \in C^\infty(M)$ solving the
coupled generalized Einstein and Maxwell equations
$\mathrm{Ric} + \mathrm{Hess}\,f - \frac{1}{2} H^2 = 0$ and
$\Delta^g H + \mathcal{L}_{\nabla f} H = 0$. -/
structure IsSteadyGradientGeneralizedRicciSoliton (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {m l : ℕ} (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) (f : M → ℝ) : Prop where
  /-- The $3$-form $H$ is closed ($dH = 0$). -/
  isClosed : TauCeti.mextDerivₗ I 3 H = 0
  /-- The dilaton potential $f$ is $C^\infty$-smooth on $M$. -/
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ f
  /-- The coupled generalized Einstein equation
  $\mathrm{Ric} + \mathrm{Hess}\,f - \frac{1}{2} H^2 = 0$ holds at every point. -/
  einstein_eq : ∀ (x : M) (u v : TangentSpace I x),
    (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
      hessian I f x u v - (1 / 2 : ℝ) * threeFormCircProd I H x u v = 0
  /-- The coupled generalized Maxwell equation
  $\Delta^g H + \mathcal{L}_{\nabla f} H = 0$ holds globally. -/
  maxwell_eq :
    SmoothForm.hodgeLaplacian o hm H + ⟨TauCeti.mlieDerivForm (mgradient I f) H.1,
      SmoothForm.mlieDerivForm_mem_smoothBundleForms H (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) contMDiff)⟩ = 0

variable {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

private theorem contMDiff_mgradient_infty {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
    ContMDiff I I.tangent ∞ (fun y ↦ (mgradient I f y : TangentBundle I M)) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact contMDiff_mgradient (n := ∞) hf

private theorem hodgeLaplacian_threeForm_eq_mextDeriv_codifferential {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    {H : SmoothForm I M ℝ 3} (hclosed : TauCeti.mextDerivₗ I 3 H = 0) :
    SmoothForm.hodgeLaplacian o hm H =
      TauCeti.mextDerivₗ I 2 (SmoothForm.codifferential o hm H) := by
  rcases l with _ | l'
  · exact SmoothForm.hodgeLaplacian_add_one_zero o hm H
  · rw [SmoothForm.hodgeLaplacian_add_one_add_one o hm (by omega), hclosed, map_zero, zero_add]

/-- Characterization of `Manifold.IsSteadyGradientGeneralizedRicciSoliton` in terms of
its defining equations. -/
@[simp, grind =] theorem isSteadyGradientGeneralizedRicciSoliton_iff [T2Space M] {m l : ℕ}
    {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m}
    {H : SmoothForm I M ℝ 3} {f : M → ℝ} :
    IsSteadyGradientGeneralizedRicciSoliton I o hm H f ↔
      TauCeti.mextDerivₗ I 3 H = 0 ∧ ∃ hf : ContMDiff I 𝓘(ℝ) ∞ f,
        (∀ (x : M) (u v : TangentSpace I x),
          (CovariantDerivative.leviCivitaConnection I M).ricciTensor x u v +
            hessian I f x u v - (1 / 2 : ℝ) * threeFormCircProd I H x u v = 0) ∧
        SmoothForm.hodgeLaplacian o hm H + ⟨TauCeti.mlieDerivForm (mgradient I f) H.1,
          SmoothForm.mlieDerivForm_mem_smoothBundleForms H (by
            let _ : IsManifold I (∞ + 1) M := by
              simpa using (inferInstance : IsManifold I ∞ M)
            exact contMDiff_mgradient (n := ∞) hf)⟩ = 0 :=
  ⟨fun ⟨hc, hf, he, hm'⟩ ↦ ⟨hc, hf, he, hm'⟩, fun ⟨hc, hf, he, hm'⟩ ↦ ⟨hc, hf, he, hm'⟩⟩

/-- **Reduction to classical steady gradient Ricci solitons**: when $H = 0$, every steady gradient
generalized Ricci soliton is a steady gradient Ricci soliton ($\lambda = 0$). -/
theorem IsSteadyGradientGeneralizedRicciSoliton.isGradientRicciSoliton_of_zero [T2Space M]
    {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm 0 f) :
    IsGradientRicciSoliton I f 0 where
  contMDiff := hsol.contMDiff
  bakryEmeryRicci_eq x u v := by
    have he := hsol.einstein_eq x u v
    simp only [threeFormCircProd_zero, mul_zero, sub_zero] at he
    rw [bakryEmeryRicci_apply, zero_mul]; exact he

/-- For $H = 0$, steady gradient generalized Ricci solitons coincide with classical steady
gradient Ricci solitons ($\lambda = 0$). -/
theorem isSteadyGradientGeneralizedRicciSoliton_zero_iff [T2Space M] {m l : ℕ}
    {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m} {f : M → ℝ} :
    IsSteadyGradientGeneralizedRicciSoliton I o hm 0 f ↔ IsGradientRicciSoliton I f 0 := by
  refine ⟨IsSteadyGradientGeneralizedRicciSoliton.isGradientRicciSoliton_of_zero, fun hgrs ↦ ?_⟩
  refine ⟨map_zero _, hgrs.contMDiff, fun x u v ↦ ?_, ?_⟩
  · have hb := hgrs.bakryEmeryRicci_eq x u v
    rw [bakryEmeryRicci_apply, zero_mul] at hb; rw [threeFormCircProd_zero, mul_zero, sub_zero]
    exact hb
  · have hlie : TauCeti.mlieDerivForm (mgradient I f)
        ((0 : SmoothForm I M ℝ (2 + 1)) : RoughForm I M ℝ (2 + 1)) = 0 := by
      have hint : RoughForm.interior (mgradient I f)
          ((0 : SmoothForm I M ℝ (2 + 1)) : RoughForm I M ℝ (2 + 1)) = 0 := by
        funext y; ext u; rw [RoughForm.interior_apply_eq_curryLeft]
        change (0 : TangentSpace I y [⋀^Fin (2 + 1)]→L[ℝ] ℝ).curryLeft (mgradient I f y) u = 0
        simp
      rw [SmoothForm.mlieDerivForm_eq_mextDeriv_interior
        ((contMDiff_mgradient_infty hgrs.contMDiff).mdifferentiable (by simp))
        ((SmoothForm.isClosed_def _).mpr (by simp)), hint, TauCeti.mextDeriv_zero]
    apply Subtype.ext; simp

/-- **Generalized soliton trace identity**: for any steady gradient generalized Ricci soliton
$(g, H, f)$, $\mathrm{Scal}(x) + \Delta f(x) = \frac{3}{2} |H|_x^2$ at every point $x \in M$. -/
theorem IsSteadyGradientGeneralizedRicciSoliton.scalarCurvature_add_laplaceBeltrami [T2Space M]
    {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m}
    {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) (x : M) :
    (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x +
      laplaceBeltrami I f x = (3 / 2 : ℝ) * threeFormNormSq I H x := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  rw [(CovariantDerivative.leviCivitaConnection I M).scalarCurvature_eq_sum x b,
    laplaceBeltrami_eq_sum_hessian I f x b, ← Finset.sum_add_distrib,
    threeFormNormSq_eq_sum_threeFormCircProd I H x b]
  simp_rw [fun i ↦ sub_eq_zero.mp (hsol.einstein_eq x (b i) (b i)), ← Finset.mul_sum]; ring

/-- **Closedness of the gauge $2$-form** (Garcia-Fernandez and Streets 2021, Proposition 4.33):
on any steady gradient generalized Ricci soliton $(g, H, f)$, the $2$-form
$\beta = d^* H + \iota_{\nabla f} H$ is closed ($d\beta = 0$). -/
theorem IsSteadyGradientGeneralizedRicciSoliton.isClosed_codifferential_add_interior [T2Space M]
    {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m}
    {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) :
    TauCeti.mextDerivₗ I 2 (SmoothForm.codifferential o hm H +
      ⟨RoughForm.interior (mgradient I f) H.1, (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩) = 0 := by
  rw [map_add, ← hodgeLaplacian_threeForm_eq_mextDeriv_codifferential o hm hsol.isClosed]
  have hcartan : TauCeti.mextDerivₗ I 2 ⟨RoughForm.interior (mgradient I f) H.1,
      (H.isSmoothForm.interior
        (contMDiff_mgradient_infty hsol.contMDiff)).mem_smoothBundleForms⟩ =
      ⟨TauCeti.mlieDerivForm (mgradient I f) H.1, SmoothForm.mlieDerivForm_mem_smoothBundleForms H
        (contMDiff_mgradient_infty hsol.contMDiff)⟩ := by
    apply Subtype.ext; rw [TauCeti.mextDerivₗ_apply]
    exact (SmoothForm.mlieDerivForm_eq_mextDeriv_interior
      ((contMDiff_mgradient_infty hsol.contMDiff).mdifferentiable (by simp))
      ((SmoothForm.isClosed_def H).mpr (by
        rw [← TauCeti.mextDerivₗ_apply I 3 H, hsol.isClosed]; rfl))).symm
  rw [hcartan]; exact hsol.maxwell_eq

/-! ### 2. Gauge vanishing on compact manifolds and constancy of the dilaton functional -/

private theorem alternatingFormEquiv_wedgeLeft
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (u : V) {l : ℕ} (y : ⋀[ℝ]^l V) :
    TauCeti.alternatingFormEquiv V (l + 1) (TauCeti.ExteriorAlgebra.wedgeLeft u l y) =
      ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
        ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
          (TauCeti.alternatingFormEquiv V l y)) := by
  let L₁ : ⋀[ℝ]^l V →ₗ[ℝ] V [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    (TauCeti.alternatingFormEquiv V (l + 1)).toLinearMap.comp
      (TauCeti.ExteriorAlgebra.wedgeLeft u l)
  let L₂ : ⋀[ℝ]^l V →ₗ[ℝ] V [⋀^Fin (l + 1)]→L[ℝ] ℝ :=
    { toFun z := ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
        ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
          (TauCeti.alternatingFormEquiv V l z))
      map_add' z₁ z₂ := by ext w; simp [ContinuousAlternatingMap.domDomCongr_apply]
      map_smul' c z := by ext w; simp [ContinuousAlternatingMap.domDomCongr_apply] }
  suffices h : L₁ = L₂ from LinearMap.congr_fun h y
  refine exteriorPower.linearMap_ext (R := ℝ) (M := V) (n := l) (AlternatingMap.ext fun v ↦ ?_)
  change L₁ (exteriorPower.ιMulti ℝ l v) = L₂ (exteriorPower.ιMulti ℝ l v)
  dsimp only [L₁, L₂, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
  have hsub : exteriorPower.wedge ℝ V 1 l (exteriorPower.ιMulti ℝ 1 ![u])
      (exteriorPower.ιMulti ℝ l v) = exteriorPower.ιMulti ℝ (1 + l) (Fin.append ![u] v) :=
    Subtype.ext (by simp only [exteriorPower.coe_wedge, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.ιMulti_mul_ιMulti])
  rw [TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, ← TauCeti.alternatingFormEquiv_wedge, hsub]
  refine ContinuousAlternatingMap.ext fun w ↦ ?_
  rw [ContinuousAlternatingMap.domDomCongr_apply, TauCeti.alternatingFormEquiv_ιMulti_apply,
    TauCeti.alternatingFormEquiv_ιMulti_apply]
  rw [← Matrix.det_reindex_self (finCongr (by omega : 1 + l = l + 1))]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
  congr 1
  cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
    rw [Fin.append, show (finCongr (by omega : 1 + l = l + 1)).symm j'.succ = Fin.natAdd 1 j' from
      Fin.ext (by simp; omega)]
    simp

private theorem curryLeft_eq_smul_formHodgeStar_wedge_formHodgeStar
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {m k l : ℕ} [_i : Fact (Module.finrank ℝ V = m)] (o : _root_.Orientation ℝ V (Fin m))
    (hkl : k + 1 + l = Module.finrank ℝ V) (hlk : l + 1 + k = Module.finrank ℝ V)
    (u : V) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℝ) : α.curryLeft u = (-1 : ℝ) ^ (Module.finrank ℝ V * k) •
      o.formHodgeStar hlk
        (ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 1 + l = l + 1))
          ((TauCeti.alternatingFormEquiv V 1 (exteriorPower.ιMulti ℝ 1 ![u])).wedge
            (o.formHodgeStar hkl α))) := by
  obtain ⟨a, rfl⟩ := (TauCeti.alternatingFormEquiv V (k + 1)).surjective α
  rw [← TauCeti.alternatingFormEquiv_koszulDifferential,
    o.koszulDifferential_eq_smul_hodgeStar_wedgeLeft_hodgeStar u hkl hlk a,
    map_smul, _root_.Orientation.formHodgeStar_alternatingFormEquiv o hkl a,
    ← alternatingFormEquiv_wedgeLeft u (o.hodgeStar hkl a),
    _root_.Orientation.formHodgeStar_alternatingFormEquiv o hlk]

omit [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mextDeriv_ofFunction_eq_alternatingFormEquiv {f : M → ℝ} (x : M) :
    TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f) x =
      TauCeti.alternatingFormEquiv (TangentSpace I x) 1
        (exteriorPower.ιMulti ℝ 1 ![mgradient I f x]) := by
  ext v; rw [TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
    TauCeti.alternatingFormEquiv_ιMulti_apply, Matrix.det_unique, Matrix.of_apply,
    Fin.default_eq_zero, Matrix.cons_val_zero, inner_mgradient]

private theorem codifferential_exp_neg_smul {m l : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hm : 2 + 1 + l = m)
    (H : SmoothForm I M ℝ 3) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) :
    let uH : SmoothForm I M ℝ 3 := ⟨fun y ↦ Real.exp (-f y) • H.1 y,
      (H.isSmoothForm.fun_smul (Real.contDiff_exp.contMDiff.comp hf.neg)).mem_smoothBundleForms⟩
    (SmoothForm.codifferential o hm uH).1 x = Real.exp (-f x) •
      ((SmoothForm.codifferential o hm H).1 x + RoughForm.interior (mgradient I f) H.1 x) := by
  intro uH; have hlk : l + 1 + 2 = m := by omega
  have hu : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ Real.exp (-f y)) :=
    Real.contDiff_exp.contMDiff.comp hf.neg
  have hstar_uH : TauCeti.RoughForm.hodgeStar o hm uH.1 =
      fun y ↦ Real.exp (-f y) • TauCeti.RoughForm.hodgeStar o hm H.1 y := by
    funext y; let := o.fact_finrank_tangentSpace y
    rw [TauCeti.RoughForm.hodgeStar_apply, TauCeti.RoughForm.hodgeStar_apply, map_smul]
  have hdu : TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I (fun y ↦ Real.exp (-f y))) x =
      (-Real.exp (-f x)) • TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f) x := by
    ext v; rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
      TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      TauCeti.mextDeriv_ofFunction, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    have hderiv : HasDerivAt (Real.exp ∘ fun t : ℝ ↦ -t) (-Real.exp (-f x)) (f x) := by
      simpa only [Function.comp_apply, mul_neg, mul_one] using
        (Real.hasDerivAt_exp (-f x)).comp (f x) (hasDerivAt_neg (f x))
    rw [show (fun y ↦ Real.exp (-f y)) = (Real.exp ∘ fun t : ℝ ↦ -t) ∘ f from rfl,
      mvfderiv_comp x ((Real.contDiff_exp.contMDiff.comp
        (contMDiff_neg (I := 𝓘(ℝ, ℝ)) (n := ∞))).mdifferentiableAt (by simp))
        (hf.mdifferentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv, (HasDerivAt.hasFDerivAt hderiv).fderiv]
    simp [mvfderiv, mul_comm]
  have hstarH_diff : MDifferentiableAt I (I.prod 𝓘(ℝ, E [⋀^Fin l]→L[ℝ] ℝ)) (fun y ↦
      TotalSpace.mk' (E [⋀^Fin l]→L[ℝ] ℝ) y (TauCeti.RoughForm.hodgeStar o hm H.1 y)) x := by
    simpa only [SmoothForm.coe_hodgeStar] using (SmoothForm.hodgeStar o hm H).mdifferentiableAt x
  have hd_uH : TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar o hm uH.1) x =
      (-Real.exp (-f x)) •
        ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 0 + 1 + l = l + 1))
          ((TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction I f) x).wedge
            (TauCeti.RoughForm.hodgeStar o hm H.1 x)) +
      Real.exp (-f x) • TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar o hm H.1) x := by
    ext v; simp only [hstar_uH,
      TauCeti.mextDeriv_fun_smul (hu.mdifferentiableAt (by simp)) hstarH_diff v,
      TauCeti.RoughForm.wedge_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.domDomCongr_apply,
      ContinuousAlternatingMap.wedge_def, ContinuousAlternatingMap.pairedWedge_apply,
      ContinuousLinearMap.mul_apply', hdu, smul_eq_mul, Finset.mul_sum,
      Units.smul_def, zsmul_eq_mul, finCongr, Equiv.coe_fn_mk]
    congr 1; refine Finset.sum_congr rfl fun σ _ ↦ ?_; ring
  have hmf := mextDeriv_ofFunction_eq_alternatingFormEquiv (I := I) (f := f) x
  let := o.fact_finrank_tangentSpace x
  let Hx : TangentSpace I x [⋀^Fin (2 + 1)]→L[ℝ] ℝ := H.1 x
  rw [SmoothForm.codifferential_apply o hm hlk uH, SmoothForm.codifferential_apply o hm hlk H,
    Submodule.coe_smul, Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply,
    SmoothForm.coe_hodgeStar, SmoothForm.coe_hodgeStar,
    TauCeti.mextDerivₗ_apply, TauCeti.mextDerivₗ_apply,
    SmoothForm.coe_hodgeStar, SmoothForm.coe_hodgeStar,
    TauCeti.RoughForm.hodgeStar_apply, TauCeti.RoughForm.hodgeStar_apply,
    hd_uH, hmf, map_add, map_smul, map_smul, RoughForm.interior_apply_eq_curryLeft]
  change (-1 : ℝ) ^ (m * (2 + 2) + 1) •
      (-Real.exp (-f x) • ((o.orientationAt x).formHodgeStar
          (hlk.trans (o.fact_finrank_tangentSpace x).out.symm)
          (ContinuousAlternatingMap.domDomCongr (finCongr (by omega : 0 + 1 + l = l + 1))
            ((TauCeti.alternatingFormEquiv (TangentSpace I x) 1
                (exteriorPower.ιMulti ℝ 1 ![mgradient I f x])).wedge
              (TauCeti.RoughForm.hodgeStar o hm H.1 x)))) +
        Real.exp (-f x) • ((o.orientationAt x).formHodgeStar
          (hlk.trans (o.fact_finrank_tangentSpace x).out.symm)
          (TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar o hm H.1) x))) =
    Real.exp (-f x) • ((-1 : ℝ) ^ (m * (2 + 2) + 1) •
        ((o.orientationAt x).formHodgeStar (hlk.trans (o.fact_finrank_tangentSpace x).out.symm)
          (TauCeti.mextDeriv (TauCeti.RoughForm.hodgeStar o hm H.1) x)) +
      Hx.curryLeft (mgradient I f x))
  rw [curryLeft_eq_smul_formHodgeStar_wedge_formHodgeStar (V := TangentSpace I x)
    (o.orientationAt x) (hm.trans (o.fact_finrank_tangentSpace x).out.symm)
    (hlk.trans (o.fact_finrank_tangentSpace x).out.symm) (mgradient I f x) Hx,
    show (-1 : ℝ) ^ (Module.finrank ℝ (TangentSpace I x) * 2) = (-1 : ℝ) ^ (m * 2) by
      rw [(o.fact_finrank_tangentSpace x).out], TauCeti.RoughForm.hodgeStar_apply]
  have hsign1 : (-1 : ℝ) ^ (m * (2 + 2) + 1) * (-Real.exp (-f x)) =
      Real.exp (-f x) * (-1 : ℝ) ^ (m * 2) := by
    rw [pow_add, pow_one, Even.neg_one_pow ⟨m * 2, by ring⟩, Even.neg_one_pow ⟨m, by ring⟩]; ring
  rw [smul_add, smul_smul, smul_smul, hsign1, ← smul_smul, smul_add, add_comm, mul_smul,
    smul_comm ((-1 : ℝ) ^ (m * (2 + 2) + 1)) (Real.exp (-f x))]

/-- **Vanishing of the gauge $2$-form on compact boundaryless manifolds**
(Garcia-Fernandez and Streets 2021, Proposition 4.33): on a compact oriented boundaryless
Riemannian manifold, any steady gradient generalized Ricci soliton $(g, H, f)$ satisfies
$d^* H + \iota_{\nabla f} H = 0$. -/
theorem IsSteadyGradientGeneralizedRicciSoliton.codifferential_add_interior_eq_zero
    [T2Space M] [I.Boundaryless] [CompactSpace M] {m l : ℕ}
    {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m}
    {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) :
    SmoothForm.codifferential o hm H +
      ⟨RoughForm.interior (mgradient I f) H.1, (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ = 0 := by
  have : NeZero m := ⟨by omega⟩
  let β : SmoothForm I M ℝ 2 := SmoothForm.codifferential o hm H +
    ⟨RoughForm.interior (mgradient I f) H.1,
      (H.isSmoothForm.interior (contMDiff_mgradient_infty hsol.contMDiff)).mem_smoothBundleForms⟩
  let uH : SmoothForm I M ℝ 3 := ⟨fun y ↦ Real.exp (-f y) • H.1 y, (H.isSmoothForm.fun_smul
    (Real.contDiff_exp.contMDiff.comp hsol.contMDiff.neg)).mem_smoothBundleForms⟩
  let wβ : SmoothForm I M ℝ 2 := ⟨fun y ↦ Real.exp (-f y / 2) • β.1 y, (β.isSmoothForm.fun_smul
    (Real.contDiff_exp.contMDiff.comp (hsol.contMDiff.neg.div_const 2))).mem_smoothBundleForms⟩
  have hadj := SmoothForm.integralTopForm_inner_mextDeriv_eq_inner_codifferential o hm β uH
    (.inl ((TauCeti.mem_compactlySupportedForms I).mpr (_root_.isClosed_tsupport _).isCompact))
  rw [hsol.isClosed_codifferential_add_interior] at hadj
  have hzero_lhs : TauCeti.integralTopForm o
      (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) (2 + 1)
        ((0 : SmoothForm I M ℝ (2 + 1)).1 x) (uH.1 x) • riemannianVolumeForm o x) = 0 := by
    convert TauCeti.integralTopForm_zero o using 2; ext x; simp
  rw [hzero_lhs, eq_comm] at hadj
  have hpt : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) 2
      (β.1 x) ((SmoothForm.codifferential o hm uH).1 x) • riemannianVolumeForm o x) =
      fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) 2
        (wβ.1 x) (wβ.1 x) • riemannianVolumeForm o x := by
    funext x; congr 1; rw [codifferential_exp_neg_smul o hm H hsol.contMDiff x]
    change TauCeti.alternatingFormInner (TangentSpace I x) 2 (β.1 x) (Real.exp (-f x) • β.1 x) =
      TauCeti.alternatingFormInner (TangentSpace I x) 2
        (Real.exp (-f x / 2) • β.1 x) (Real.exp (-f x / 2) • β.1 x)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hpt] at hadj
  have hwβ_zero : wβ = 0 :=
    (SmoothForm.integralTopForm_inner_self_smul_riemannianVolumeForm_eq_zero_iff
      o (show 2 + (l + 1) = m by omega) ((TauCeti.mem_compactlySupportedForms I).mpr
        (_root_.isClosed_tsupport _).isCompact)).mp hadj
  apply Subtype.ext; funext x
  exact (smul_eq_zero.mp (congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.1 x) hwβ_zero)).resolve_left
    (Real.exp_ne_zero _)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
private theorem mvfderiv_mul_const_right {f : M → ℝ} {p : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f p) (c : ℝ) (v : TangentSpace I p) :
    mvfderiv I (fun q ↦ f q * c) p v = mvfderiv I f p v * c := by
  rw [show (fun q ↦ f q * c) = f * fun _ ↦ c from rfl, mvfderiv_mul hf mdifferentiableAt_const]
  simp only [smul_apply, mvfderiv_const, smul_zero, zero_add, smul_eq_mul, mul_comm]

/-- **Differential identity for the dilaton functional**
(Garcia-Fernandez and Streets 2021, Proposition 4.33): on any steady gradient generalized Ricci
soliton $(g, H, f)$ without boundary, for every $p \in M$ and $v \in T_p M$,
$d(-\Delta f + |\nabla f|^2 - |H|^2)_p(v) =
\langle d^* H + \iota_{\nabla f} H, \iota_v H \rangle_p$. -/
theorem IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_inner
    [T2Space M] [I.Boundaryless] {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)}
    {hm : 2 + 1 + l = m} {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) (p : M) (v : TangentSpace I p) :
    mvfderiv I (dilatonFunctional H f) p v = TauCeti.alternatingFormInner (TangentSpace I p) 2
      ((SmoothForm.codifferential o hm H).1 p + RoughForm.interior (mgradient I f) H.1 p)
      (ContinuousAlternatingMap.curryLeft (H.1 p) v) := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let cov := CovariantDerivative.leviCivitaConnection I M
  have hcov := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let U := Metric.ball (0 : TangentSpace I p)
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose
  let hU : IsNormalDomain I M p U :=
    (exists_isNormalDomain_ball (I := I) (M := M) p).choose_spec.2
  let b := stdOrthonormalBasis ℝ (TangentSpace I p)
  let e := normalOrthonormalFrame I M p U b
  have he_diff (i) : MDiffAt (T% (e i)) p :=
    ((hU.contMDiffOn_normalOrthonormalFrame b i).contMDiffAt
      (hU.isOpen_image.mem_nhds hU.self_mem_image)).mdifferentiableAt (by simp)
  have he_self (i) : e i p = b i := hU.normalOrthonormalFrame_self b i
  have he_cov (i) : cov (e i) p = 0 := hU.leviCivitaConnection_normalOrthonormalFrame_self b i
  have hv_exp : v = ∑ r, inner ℝ (b r) v • b r := (b.sum_repr' v).symm
  have hlin_sum (L : TangentSpace I p →L[ℝ] ℝ) : ∑ r, inner ℝ (b r) v * L (b r) = L v := by
    conv_rhs => rw [hv_exp, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
  have hFd : MDiffAt (T% (mgradient I f)) p :=
    (contMDiff_mgradient_infty hsol.contMDiff).mdifferentiableAt (by simp)
  have hd_norm_grad : mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) p v =
      2 * hessian I f p v (mgradient I f p) := by
    have hm_in := hcov.mvfderiv_inner_eq (FiberBundle.extend E v) hFd hFd
    simp only [FiberBundle.extend_apply_self] at hm_in
    rw [show (fun y ↦ ‖mgradient I f y‖ ^ 2) = fun y ↦ inner ℝ (mgradient I f y) (mgradient I f y)
      from funext fun y ↦ (real_inner_self_eq_norm_sq _).symm,
      hm_in, real_inner_comm _ (mgradient I f p), ← two_mul, ← hessian_def]
  have hhom : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E) y (cov (mgradient I f) y)) Set.univ :=
    (inferInstance : CovariantDerivative.ContMDiffCovariantDerivative cov ∞).contMDiff.contMDiff
      (contMDiff_mgradient_infty hsol.contMDiff).contMDiffOn
  have heinst_deriv (r i) : cov.derivRicciTensor p (b r) (b i) (b i) +
      inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) p (b i) (b i)) (b r) =
      (1 / 2 : ℝ) * mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) := by
    have h0 : mvfderiv I (((fun q ↦ cov.ricciTensor q (e r q) (e i q)) +
        fun q ↦ hessian I f q (e r q) (e i q)) -
        fun q ↦ threeFormCircProd I H q (e r q) (e i q) * (1 / 2 : ℝ)) p (b i) = 0 := by
      rw [show (((fun q ↦ cov.ricciTensor q (e r q) (e i q)) +
          fun q ↦ hessian I f q (e r q) (e i q)) -
          fun q ↦ threeFormCircProd I H q (e r q) (e i q) * (1 / 2 : ℝ)) = 0 from
          funext fun q ↦ by
            have heq := hsol.einstein_eq q (e r q) (e i q)
            simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]; linarith,
        mvfderiv_zero, zero_apply]
    have hric_diff := cov.mdifferentiableAt_ricciTensor_apply (he_diff r) (he_diff i)
    have hhess_diff : MDifferentiableAt I 𝓘(ℝ) (fun q ↦ hessian I f q (e r q) (e i q)) p := by
      simp only [hessian_def]
      exact mdifferentiableAt_inner
        (((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply
          (he_diff r)) (he_diff i)
    have hcirc_diff := mdifferentiableAt_threeFormCircProd H (he_diff r) (he_diff i)
    have hcirc_half : MDifferentiableAt I 𝓘(ℝ)
        (fun q ↦ threeFormCircProd I H q (e r q) (e i q) * (1 / 2 : ℝ)) p :=
      hcirc_diff.mul mdifferentiableAt_const
    rw [mvfderiv_sub (hric_diff.add hhess_diff) hcirc_half, sub_apply,
      mvfderiv_add hric_diff hhess_diff, add_apply, mvfderiv_mul_const_right hcirc_diff] at h0
    have hd_ric : mvfderiv I (fun q ↦ cov.ricciTensor q (e r q) (e i q)) p (b i) =
        cov.derivRicciTensor p (b r) (b i) (b i) := by
      have h1 := cov.derivRicciTensor_apply (he_diff r) (he_diff i) (b i)
      rw [he_self, he_self, he_cov, he_cov] at h1
      simp only [zero_apply, map_zero, LinearMap.zero_apply, sub_zero] at h1; exact h1.symm
    have hd_hess : mvfderiv I (fun q ↦ hessian I f q (e r q) (e i q)) p (b i) =
        inner ℝ (cov.secondCovariantDerivative cov (mgradient I f) p (b i) (b i)) (b r) := by
      let hessForm (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
        (innerSL ℝ).comp (cov (mgradient I f) y)
      have hhess_pair {σ τ : Π y : M, TangentSpace I y}
          (hσ : MDiffAt (T% σ) p) (hτ : MDiffAt (T% τ) p) :
          MDiffAt (fun y ↦ hessForm y (σ y) (τ y)) p := by
        simp only [hessForm, ContinuousLinearMap.coe_comp, Function.comp_apply,
          innerSL_apply_apply]
        exact mdifferentiableAt_inner
          (((hhom.contMDiffAt Filter.univ_mem).mdifferentiableAt (by simp)).clm_bundle_apply
            hσ) hτ
      obtain ⟨V, hV, hVp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b r)
      obtain ⟨W, hW, hWp⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
      have h1 := inner_secondCovariantDerivative_mgradient_eq_mvfderiv_hessian
        hsol.contMDiff hV (hW.mdifferentiable (by simp) p) (b i)
      have hd1 := cov.derivBilinearTensor_apply (b := hessForm) (fun _ _ ↦ hhess_pair)
        (he_diff r) (he_diff i) (b i)
      have hd2 := cov.derivBilinearTensor_apply (b := hessForm) (fun _ _ ↦ hhess_pair)
        (hV.mdifferentiable (by simp) p) (hW.mdifferentiable (by simp) p) (b i)
      rw [he_self, he_self, he_cov, he_cov] at hd1
      rw [hVp, hWp] at h1 hd2
      dsimp only [cov] at hd1 hd2 ⊢
      simp only [hessForm, ContinuousLinearMap.coe_comp, Function.comp_apply, innerSL_apply_apply,
        zero_apply, map_zero, sub_zero] at hd1 hd2
      simp only [hessian_def] at h1 ⊢
      rw [← hd1, hd2, ← h1]
      exact inner_secondCovariantDerivative_mgradient_comm hsol.contMDiff p (b i) (b r) (b i)
    rw [hd_ric, hd_hess] at h0; linarith
  have htr_deriv (r) : mvfderiv I cov.scalarCurvature p (b r) +
      2 * mvfderiv I (laplaceBeltrami I f) p (b r) +
      2 * cov.ricciTensor p (b r) (mgradient I f p) =
      ∑ i, mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) := by
    have ht : cov.torsion = 0 := CovariantDerivative.torsion_leviCivitaConnection_eq_zero I
    have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ heinst_deriv r i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum; dsimp only [cov] at hsum
    simp_rw [hcov.derivRicciTensor_comm ht p (b r)] at hsum
    have hbianchi := hcov.two_mul_sum_derivRicciTensor_eq_mvfderiv_scalarCurvature ht p b (b r)
    have hboch := sum_inner_secondCovariantDerivative_mgradient_self hsol.contMDiff p b (b r)
    simp only [cov] at hbianchi hboch ⊢; linarith
  have hSdiff := cov.contMDiff_scalarCurvature.mdifferentiable (by simp) p
  have hLdiff := (contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl (by simp)
    hsol.contMDiff).mdifferentiable (by simp) p
  have hNdiff := (contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff).mdifferentiable (by simp) p
  have hH2diff := mdifferentiableAt_threeFormNormSq H p
  have hd_tr : mvfderiv I cov.scalarCurvature p v + mvfderiv I (laplaceBeltrami I f) p v =
      (3 / 2 : ℝ) * mvfderiv I (threeFormNormSq I H) p v := by
    have h1 := congrArg (fun g : M → ℝ ↦ mvfderiv I g p v) (funext fun y ↦
      (hsol.scalarCurvature_add_laplaceBeltrami y).trans (mul_comm _ _) :
        cov.scalarCurvature + laplaceBeltrami I f = fun y ↦ threeFormNormSq I H y * (3 / 2 : ℝ))
    rw [mvfderiv_add hSdiff hLdiff, add_apply,
      mvfderiv_mul_const_right hH2diff, mul_comm] at h1; exact h1
  have htr_deriv_v : mvfderiv I cov.scalarCurvature p v +
      2 * mvfderiv I (laplaceBeltrami I f) p v + 2 * cov.ricciTensor p v (mgradient I f p) =
      ∑ r, inner ℝ (b r) v *
        ∑ i, mvfderiv I (fun q ↦ threeFormCircProd I H q (e r q) (e i q)) p (b i) := by
    have hsum := Finset.sum_congr rfl fun r (_ : r ∈ Finset.univ) ↦
      congrArg (inner ℝ (b r) v * ·) (htr_deriv r)
    simp only [mul_add, Finset.sum_add_distrib, mul_left_comm _ (2 : ℝ),
      ← Finset.mul_sum] at hsum
    have hR_lin : ∑ r, inner ℝ (b r) v * cov.ricciTensor p (b r) (mgradient I f p) =
        cov.ricciTensor p v (mgradient I f p) := by
      conv_rhs => rw [hv_exp, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hlin_sum _, hlin_sum _, hR_lin] at hsum; exact hsum
  have hnorm_id := mvfderiv_threeFormNormSq_eq_two_mul_inner_codifferential_of_isNormalDomain
    o hm H hsol.isClosed hU v
  have hd_dil : mvfderiv I (dilatonFunctional H f) p v = -mvfderiv I (laplaceBeltrami I f) p v +
      mvfderiv I (fun y ↦ ‖mgradient I f y‖ ^ 2) p v - mvfderiv I (threeFormNormSq I H) p v := by
    rw [show dilatonFunctional H f = (-laplaceBeltrami I f +
        fun y ↦ ‖mgradient I f y‖ ^ 2) - threeFormNormSq I H from rfl,
      mvfderiv_sub (hLdiff.neg.add hNdiff) hH2diff, sub_apply,
      mvfderiv_add hLdiff.neg hNdiff, add_apply, mvfderiv_neg, neg_apply]
  have heinst_v := hsol.einstein_eq p v (mgradient I f p)
  have hcirc_v : threeFormCircProd I H p v (mgradient I f p) =
      TauCeti.alternatingFormInner (TangentSpace I p) 2
        (RoughForm.interior (mgradient I f) H.1 p)
        (ContinuousAlternatingMap.curryLeft (H.1 p) v) := by
    rw [threeFormCircProd_comm, threeFormCircProd_def, RoughForm.interior_apply_eq_curryLeft]; rfl
  rw [hcirc_v] at heinst_v
  rw [hd_dil, hd_norm_grad, map_add, LinearMap.add_apply]
  dsimp only [cov, b, e, U] at hd_tr htr_deriv_v
  dsimp only at hnorm_id
  linarith

/-- **Vanishing of the dilaton differential when the gauge $2$-form vanishes**
(Garcia-Fernandez and Streets 2021, Proposition 4.33): on any steady gradient generalized Ricci
soliton $(g, H, f)$ without boundary satisfying $d^* H + \iota_{\nabla f} H = 0$, the differential
of $-\Delta f + |\nabla f|^2 - |H|^2$ vanishes identically on $M$. -/
theorem IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_zero [T2Space M]
    [I.Boundaryless] {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m}
    {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f)
    (hgauge : SmoothForm.codifferential o hm H + ⟨RoughForm.interior (mgradient I f) H.1,
      (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ =
      0) (x : M) : mvfderiv I (dilatonFunctional H f) x = 0 := by
  ext v; have hx := congrArg (fun φ : SmoothForm I M ℝ 2 ↦ φ.1 x) hgauge
  rw [Submodule.coe_add, Pi.add_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at hx
  rw [hsol.mvfderiv_dilaton_eq_inner x v, zero_apply, hx, map_zero, LinearMap.zero_apply]

/-- **Constancy of the dilaton functional** (Garcia-Fernandez and Streets 2021, Proposition 4.33):
on a preconnected oriented Riemannian manifold without boundary, if $(g, H, f)$ is a steady
gradient generalized Ricci soliton with $d^* H + \iota_{\nabla f} H = 0$, then
$-\Delta f + |\nabla f|^2 - |H|^2$ is constant on $M$. -/
theorem IsSteadyGradientGeneralizedRicciSoliton.dilaton_eq_const [T2Space M] [I.Boundaryless]
    [PreconnectedSpace M] {m l : ℕ} {o : TauCeti.Manifold.Orientation I M (Fin m)}
    {hm : 2 + 1 + l = m} {H : SmoothForm I M ℝ 3} {f : M → ℝ}
    (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f)
    (hgauge : SmoothForm.codifferential o hm H + ⟨RoughForm.interior (mgradient I f) H.1,
      (H.isSmoothForm.interior (by
        let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
        exact contMDiff_mgradient (n := ∞) hsol.contMDiff)).mem_smoothBundleForms⟩ =
      0) (x y : M) : dilatonFunctional H f x = dilatonFunctional H f y := by
  let _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  have hdiff : MDifferentiable I 𝓘(ℝ) (dilatonFunctional H f) := fun p ↦
    (((contMDiff_laplaceBeltrami (n := ∞) (m := ∞) (k := ∞) le_rfl (by simp)
        hsol.contMDiff).mdifferentiableAt (by simp)).neg.add
      ((contMDiff_norm_sq_mgradient (n := ∞) hsol.contMDiff).mdifferentiableAt (by simp))).sub
      (mdifferentiableAt_threeFormNormSq H p)
  exact hdiff.apply_eq_of_mfderiv_eq_zero (fun z ↦ by
    ext w; simpa [mvfderiv] using congrArg
      (fun L : TangentSpace I z →L[ℝ] ℝ ↦ L w) (hsol.mvfderiv_dilaton_eq_zero hgauge z)) x y

/-- **Vanishing of the dilaton differential on compact boundaryless manifolds**
(Garcia-Fernandez and Streets 2021, Proposition 4.33). -/
theorem IsSteadyGradientGeneralizedRicciSoliton.mvfderiv_dilaton_eq_zero_of_compactSpace
    [T2Space M] [I.Boundaryless] [CompactSpace M] {m l : ℕ}
    {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m} {H : SmoothForm I M ℝ 3}
    {f : M → ℝ} (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) (x : M) :
    mvfderiv I (dilatonFunctional H f) x = 0 :=
  hsol.mvfderiv_dilaton_eq_zero hsol.codifferential_add_interior_eq_zero x

/-- **Constancy of the dilaton functional on compact connected boundaryless manifolds**
(Garcia-Fernandez and Streets 2021, Proposition 4.33). -/
theorem IsSteadyGradientGeneralizedRicciSoliton.dilaton_eq_const_of_compactSpace [T2Space M]
    [I.Boundaryless] [CompactSpace M] [PreconnectedSpace M] {m l : ℕ}
    {o : TauCeti.Manifold.Orientation I M (Fin m)} {hm : 2 + 1 + l = m} {H : SmoothForm I M ℝ 3}
    {f : M → ℝ} (hsol : IsSteadyGradientGeneralizedRicciSoliton I o hm H f) (x y : M) :
    dilatonFunctional H f x = dilatonFunctional H f y :=
  hsol.dilaton_eq_const hsol.codifferential_add_interior_eq_zero x y

end GeneralizedSoliton

/-! ### 3. Non-vacuity and sharpness witnesses on Euclidean 3-space -/

section EuclideanWitnesses

/-- The canonical orientation on `EuclideanSpace ℝ (Fin d)` induced by its standard basis. -/
def standardOrientationEuclideanSpace (d : ℕ) :
    TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (Fin d) :=
  TauCeti.Manifold.Orientation.model (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.orientation (by simp)

private theorem ricciTensor_euclideanSpace_eq_zero (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) x) :
    (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d))).ricciTensor x u v = 0 := by
  simpa using ((isGradientRicciSoliton_const_iff 0 0).mp
    (by simpa using isGradientRicciSoliton_gaussian_euclideanSpace d 0)) x u v

private theorem altMap3_swap01 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) : α ![v, u, w] = -α ![u, v, w] := by
  have hcomp : (![u, v, w] ∘ Equiv.swap (0 : Fin 3) 1) = ![v, u, w] := by
    ext r; fin_cases r <;> rfl
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] using
    α.map_swap ![u, v, w] (show (0 : Fin 3) ≠ 1 by decide)

private theorem altMap3_swap12 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (α : V [⋀^Fin 3]→L[ℝ] ℝ) (u v w : V) : α ![u, w, v] = -α ![u, v, w] := by
  have hcomp : (![u, v, w] ∘ Equiv.swap (1 : Fin 3) 2) = ![u, w, v] := by
    ext r; fin_cases r <;> rfl
  simpa only [ContinuousAlternatingMap.coe_toAlternatingMap, hcomp] using
    α.map_swap ![u, v, w] (show (1 : Fin 3) ≠ 2 by decide)

/-- **Non-vacuity witness**: on `EuclideanSpace ℝ (Fin 3)` equipped with any orientation, the
zero $3$-form $H = 0$ and any constant function $f(x) = c$ form a steady gradient generalized
Ricci soliton. -/
theorem isSteadyGradientGeneralizedRicciSoliton_const_zero_euclideanSpace
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (Fin 3)) (c : ℝ) :
    IsSteadyGradientGeneralizedRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) o
      (show 2 + 1 + 0 = 3 by rfl) 0 (fun _ ↦ c) := by
  rw [isSteadyGradientGeneralizedRicciSoliton_zero_iff, isGradientRicciSoliton_const_iff]
  intro x u v; rw [ricciTensor_euclideanSpace_eq_zero 3 x u v, zero_mul]

/-- **Sharpness witness**: on `EuclideanSpace ℝ (Fin 3)` equipped with any orientation $o$, the
Riemannian volume $3$-form $H = \mathrm{vol}_o$ cannot form a steady gradient generalized Ricci
soliton with any constant function $f(x) = c$, confirming that the $3$-form torsion term
$-\frac{1}{2} H^2$ in the generalized Einstein equation cannot be omitted. -/
theorem not_isSteadyGradientGeneralizedRicciSoliton_vol_euclideanSpace
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (Fin 3)) (c : ℝ) :
    ¬ IsSteadyGradientGeneralizedRicciSoliton 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) o
      (show 2 + 1 + 0 = 3 by rfl) ⟨riemannianVolumeForm o,
        (TauCeti.isSmoothForm_riemannianVolumeForm o).mem_smoothBundleForms⟩ (fun _ ↦ c) := by
  intro hsol; let E3 := EuclideanSpace ℝ (Fin 3)
  let b0 := stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E3) (0 : E3))
  have htr := hsol.scalarCurvature_add_laplaceBeltrami (0 : E3)
  have hscal : (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) E3).scalarCurvature 0 = 0 := by
    rw [(CovariantDerivative.leviCivitaConnection 𝓘(ℝ, E3) E3).scalarCurvature_eq_sum 0 b0]
    exact Finset.sum_eq_zero fun i _ ↦ ricciTensor_euclideanSpace_eq_zero 3 (0 : E3) (b0 i) (b0 i)
  have hlap : laplaceBeltrami 𝓘(ℝ, E3) (fun _ ↦ c) (0 : E3) = 0 := by
    rw [laplaceBeltrami_eq_sum_hessian 𝓘(ℝ, E3) (fun _ ↦ c) (0 : E3) b0]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hessian_def, mgradient_const]
  let _ := o.fact_finrank_tangentSpace (0 : E3)
  let bpos : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) (0 : E3)) :=
    (o.orientationAt (0 : E3)).finOrthonormalBasis (by omega) Fact.out
  let vol : TangentSpace 𝓘(ℝ, E3) (0 : E3) [⋀^Fin 3]→L[ℝ] ℝ := riemannianVolumeForm o (0 : E3)
  have hnorm : TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E3) (0 : E3)) 3 vol vol = 1 := by
    rw [alternatingFormInner_three_self_eq_sum bpos]
    have h012 : vol ![bpos 0, bpos 1, bpos 2] = 1 := by
      rw [show (![bpos 0, bpos 1, bpos 2] : Fin 3 → _) = bpos by ext r; fin_cases r <;> rfl]
      exact TauCeti.riemannianVolumeForm_apply_orthonormal o (0 : E3) bpos (by simp [bpos])
    have h021 : vol ![bpos 0, bpos 2, bpos 1] = -1 := by rw [altMap3_swap12, h012]
    have h102 : vol ![bpos 1, bpos 0, bpos 2] = -1 := by rw [altMap3_swap01, h012]
    have h120 : vol ![bpos 1, bpos 2, bpos 0] = 1 := by rw [altMap3_swap12, h102]; ring
    have h201 : vol ![bpos 2, bpos 0, bpos 1] = 1 := by rw [altMap3_swap01, h021]; ring
    have h210 : vol ![bpos 2, bpos 1, bpos 0] = -1 := by rw [altMap3_swap12, h201]
    have hz (i j k : Fin 3) (h : i = j ∨ i = k ∨ j = k) :
        vol ![bpos i, bpos j, bpos k] = 0 := by
      rcases h with rfl | rfl | rfl
      · exact vol.map_eq_zero_of_eq _ (by simp) (show (0 : Fin 3) ≠ 1 by decide)
      · exact vol.map_eq_zero_of_eq _ (by simp) (show (0 : Fin 3) ≠ 2 by decide)
      · exact vol.map_eq_zero_of_eq _ (by simp) (show (1 : Fin 3) ≠ 2 by decide)
    change (1 / 6 : ℝ) * ∑ i, ∑ j, ∑ k, vol ![bpos i, bpos j, bpos k] ^ 2 = 1
    simp only [Fin.sum_univ_three, h012, h021, h102, h120, h201, h210,
      hz _ _ _ (Or.inl rfl), hz _ _ _ (Or.inr (Or.inl rfl)), hz _ _ _ (Or.inr (Or.inr rfl))]
    norm_num
  rw [threeFormNormSq_def] at htr
  dsimp only at htr
  rw [hscal, hlap, show TauCeti.alternatingFormInner (TangentSpace 𝓘(ℝ, E3) (0 : E3)) 3
    (riemannianVolumeForm o 0) (riemannianVolumeForm o 0) = 1 from hnorm] at htr
  norm_num at htr

end EuclideanWitnesses

end Manifold
