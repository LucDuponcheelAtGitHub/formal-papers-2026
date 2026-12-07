module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wolf-Juergen Beyn, Michail E. Kavousanakis,
   Yannis G. Kevrekidis, "The Right Space for Dynamics: Numerics with Diffeomorphism
   Equivariance", arXiv:2607.06536 (v1), https://arxiv.org/abs/2607.06536. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2607_06536.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Positivity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Variational Derivation of Orthogonal and Fixed Phase Conditions

Formalization of the first half of Section 3 of Beyn, Kavousanakis, and Kevrekidis
(`arXiv:2607.06536v1`) under standard Lean axioms: Frobenius norm identity, fundamental lemma of
the calculus of variations on $TM$, orthogonal phase condition (type I) with local basis normal
system and index-$1$ unique solvability, and fixed phase condition (type II) with hidden index-$2$
solvability, initial-time automatic satisfaction, and convex-interval constraint propagation.

## Main declarations

* `sum_norm_sq_mvfderiv_eq_sum_norm_sq_mgradient`, `energyPhaseFunctional_eq_integral_frobenius`
* `fundamental_lemma_calculus_of_variations_tangentBundle`
* `orthoPhaseFunctional_add_smul`, `hasDerivAt_orthoPhaseFunctional`,
  `orthoPhaseFunctional_stationary_iff`, `orthoPhaseFunctional_le_of_orthoPhaseFunc_eq_zero`,
  `orthoPhaseFunc_eq_zero_iff_inner_deriv`
* `spatialJacobianMatrix`, `orthoPhaseFunc_eq_zero_iff_matrix_mulVec`,
  `posDef_transpose_mul_spatialJacobianMatrix_iff`, `existsUnique_orthoPhaseFunc_eq_zero`
* `exists_diffeomorph_path_of_vectorField`, `hasDerivAt_fixedPhaseFunctional`,
  `fixedPhaseFunctional_stationary_iff`, `fixedPhaseConstraint_eq_zero_of_isLocalMin`,
  `fixedPhaseHiddenFunc_eq_zero_of_isFreezingSolution`,
  `fixedPhaseHiddenFunc_eq_zero_iff_matrix_mulVec`, `existsUnique_fixedPhaseHiddenFunc_eq_zero`,
  `fixedPhaseConstraint_self_eq_zero`, `fixedPhaseConstraint_eq_zero_of_hidden`

## Source correspondence

* Section 3.1 (unnumbered energy functional, `diffeoequivariance_new.tex:612-621`):
  Frobenius identity and integrated representation.
* Section 3.2, Lemma 3.1 (Eq. (3.3), `diffeoequivariance_new.tex:682-694`):
  fundamental lemma on $TM$.
* Section 3.2, Item (1) (Eqs. (3.4)–(3.6), `diffeoequivariance_new.tex:706-773`):
  orthogonal phase condition, Gram matrix, and index-$1$ solvability.
* Section 3.2, Item (2) (Eqs. (3.7)–(3.8), `diffeoequivariance_new.tex:854-890`):
  fixed phase condition, hidden index-$2$ solvability, and convex-interval constraint propagation.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_06536

open Bundle Filter MeasureTheory Set TauCeti TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

section Helpers
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Integrability of any continuous real-valued function on a compact Riemannian manifold. -/
lemma integrable_cc [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {f : M → ℝ}
    (hf : Continuous f) : Integrable f (TauCeti.riemannianVolume I M) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Derivative at `0` of a quadratic polynomial `τ ↦ a + τ * b + τ ^ 2 * c`. -/
lemma hasDerivAt_quad (a b c : ℝ) : HasDerivAt (fun τ : ℝ ↦ a + τ * b + τ ^ 2 * c) b 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).fun_add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const c)

/-- Continuity of evaluating `mvfderiv I w` against a continuous vector field. -/
lemma continuous_mvfderiv_sec [IsManifold I 1 M] {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w)
    {ν : (x : M) → TangentSpace I x} (hν : Continuous (T% ν)) :
    Continuous (fun x ↦ mvfderiv I w x (ν x)) :=
  (hw.contMDiff_mvfderiv_apply (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous.comp hν

/-- Equality under `tangentSpaceCast` along equal basepoints from equality on `1 : ℝ`. -/
lemma tangentSpaceCast_eq_of_eq {x y : M} (hy : y = x) (v : TangentSpace I y)
    (u : TangentSpace I x)
    (h : ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = ((1 : ℝ →L[ℝ] ℝ).smulRight u) 1) :
    tangentSpaceCast I y x v = u := by
  subst hy; rcases (by simpa [one_apply_eq_self] using h : v = u) with rfl; rfl

/-- Differentiation at `0` under the Riemannian volume integral on a compact manifold. -/
lemma hasDerivAt_integral_of_cont [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {F F' : ℝ → M → ℝ}
    (hF_cont : Continuous (Function.uncurry F)) (hF'_cont : Continuous (Function.uncurry F'))
    (hdiff : ∀ (τ : ℝ) (x : M), HasDerivAt (fun s ↦ F s x) (F' τ x) τ) :
    HasDerivAt (fun τ ↦ ∫ x, F τ x ∂TauCeti.riemannianVolume I M)
      (∫ x, F' 0 x ∂TauCeti.riemannianVolume I M) 0 := by
  let μ := TauCeti.riemannianVolume I M
  let D : ℝ × M → ℝ →L[ℝ] ℝ := fun p ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (F' p.1 p.2)
  have hD_eq : ∀ (τ : ℝ) (x : M), fderiv ℝ (fun s ↦ F s x) τ = D (τ, x) := fun τ x ↦ by
    rw [(hdiff τ x).hasFDerivAt.fderiv]; ext; simp [D]
  have hD_cont : Continuous (fun p : ℝ × M ↦ fderiv ℝ (fun s ↦ F s p.2) p.1) :=
    ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hF'_cont).congr
      fun p ↦ (hD_eq p.1 p.2).symm
  have hFD := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ) (F := F)
    (x₀ := (0 : ℝ)) (u := Set.univ) Filter.univ_mem (k := Set.univ) (s := Set.univ) isCompact_univ
    MeasurableSet.univ (measure_ne_top μ Set.univ) Subset.rfl hF_cont.continuousOn
    (fun x _ τ _ ↦ (hdiff τ x).differentiableAt.differentiableWithinAt) hD_cont.continuousOn
  simp only [setIntegral_univ] at hFD; refine hFD.hasDerivAt.congr_deriv ?_
  have hint : Integrable (fun x ↦ fderiv ℝ (fun s ↦ F s x) 0) μ :=
    (hD_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [ContinuousLinearMap.integral_apply hint 1]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [hD_eq 0 x]; simp [D])

/-- Manifold derivative at `τ` of an evaluation curve `s ↦ γ s x` along a diffeomorphism path. -/
lemma hasMFDerivAt_path_at {n : ℕ∞ω} {γ : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ γ p.1 p.2)) (τ : ℝ) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun s ↦ γ s x) τ ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ γ p.1 p.2) (τ, x) ((1 : ℝ), (0 : E)))) := by
  refine (((hγ (τ, x)).mdifferentiableAt one_ne_zero).hasMFDerivAt.comp τ
    ((hasMFDerivAt_id τ).prodMk (hasMFDerivAt_const x τ))).congr_mfderiv
    (ContinuousLinearMap.ext_ring ?_)
  change (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ γ p.1 p.2) (τ, x))
      (((ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ)) =
    ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ γ p.1 p.2) (τ, x)) (1, 0))) (1 : ℝ)
  simp [one_apply_eq_self]

/-- Initial velocity at `τ = 0` of `τ ↦ γ τ x` when `γ 0 = 1`. -/
lemma hasMFDerivAt_path_zero {n : ℕ∞ω} {γ : ℝ → M ≃ₘ^n⟮I, I⟯ M}
    (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ γ p.1 p.2)) (hγ0 : γ 0 = 1) (x : M) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ τ x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight
      (tangentSpaceCast I (γ 0 x) x
        (mfderiv (𝓘(ℝ, ℝ).prod I) I (fun p : ℝ × M ↦ γ p.1 p.2) (0, x) ((1 : ℝ), (0 : E))))) := by
  refine (hasMFDerivAt_path_at hγ 0 x).congr_mfderiv ?_
  have hgen : ∀ (y : M) (_ : y = x) (v : TangentSpace I y),
      (1 : ℝ →L[ℝ] ℝ).smulRight (tangentSpaceCast I y x v) = (1 : ℝ →L[ℝ] ℝ).smulRight v := by
    rintro y rfl v; rfl
  exact (hgen (γ 0 x) (by rw [hγ0, Diffeomorph.one_apply]) _).symm

/-- Constancy on a convex set `S ∋ 0` of a real function with vanishing derivative on `S`. -/
lemma eq_zero_val_of_hasDerivAt_zero_on_convex {S : Set ℝ} (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S)
    {φ : ℝ → ℝ} (hderiv : ∀ s ∈ S, HasDerivAt φ 0 s) {t : ℝ} (ht : t ∈ S) : φ t = φ 0 := by
  by_cases ht0 : t = 0
  · subst ht0; rfl
  · have hsub : uIcc 0 t ⊆ S := hS.ordConnected.uIcc_subset h0 ht
    have huniq : UniqueDiffOn ℝ (uIcc 0 t) := uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm ht0))
    have hfderiv : ∀ s ∈ uIcc 0 t, fderivWithin ℝ φ (uIcc 0 t) s = 0 := fun s hs ↦ by
      rw [(hderiv s (hsub hs)).hasFDerivAt.hasFDerivWithinAt.fderivWithin (huniq s hs)]; ext; simp
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_uIcc 0 t)
      (fun s hs ↦ (hderiv s (hsub hs)).differentiableAt.differentiableWithinAt) hfderiv
      right_mem_uIcc left_mem_uIcc

/-- Joint smoothness of the parametric time derivative `(τ, x) ↦ ∂_τ u(τ, x)`. -/
lemma contMDiff_deriv_uncurry [IsManifold I ∞ M] {u : ℝ → M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry fun τ x ↦ deriv (fun r ↦ u r x) τ) := by
  let X : (p : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
    fun p ↦ mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) id p ((1 : ℝ), (0 : E))
  have hX : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞ (T% X) :=
    TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero (n := ∞) (m := ∞) contMDiff_id (by simp)
  refine (hu.mvfderiv hX (by simp)).congr fun ⟨τ, x⟩ ↦ ?_
  have hpath : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (r, x)) τ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ, x))) := by
    refine ((hasMFDerivAt_id τ).prodMk (hasMFDerivAt_const x τ)).congr_mfderiv
      (ContinuousLinearMap.ext_ring ?_)
    change (((ContinuousLinearMap.id ℝ ℝ).prod 0) (1 : ℝ) : ℝ × E) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (τ, x))) (1 : ℝ)
    simp [X, mfderiv_id, one_apply_eq_self]; rfl
  exact (TauCeti.Manifold.hasDerivAt_comp_curve
    ((hu (τ, x)).mdifferentiableAt (by simp)) hpath).deriv

/-- Joint continuity of the Riemannian inner product of parametric gradients. -/
lemma continuous_inner_mgradient_uncurry [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {f g : ℝ → M → ℝ}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry f))
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry g)) :
    Continuous (fun p : ℝ × M ↦ inner ℝ (mgradient I (f p.1) p.2) (mgradient I (g p.1) p.2)) := by
  rw [continuous_iff_continuousAt]; rintro ⟨τ₀, x₀⟩
  let _ : IsManifold I (0 + 1) M := by rwa [zero_add]
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  let S : Set (ℝ × M) := Set.univ ×ˢ (chartAt H x₀).source
  have hS : IsOpen S := isOpen_univ.prod (chartAt H x₀).open_source
  let fr := Riemannian.Tensor.chartLocalFrame (I := I) x₀
  let ig := Riemannian.Tensor.chartInvGramMatrix (I := I) x₀
  have hG (i j : Fin (Module.finrank ℝ E)) : ContinuousOn (fun p : ℝ × M ↦ ig p.2 i j) S := by
    have h0 := (Riemannian.Tensor.contMDiffOn_chartInvGramMatrix_entry (I := I) (n := 0) x₀ i j
      ).continuousOn
    rw [TangentBundle.trivializationAt_baseSet] at h0
    exact h0.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
  have hmvf {h : ℝ → M → ℝ} (hh : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 1 (Function.uncurry h))
      (j : Fin (Module.finrank ℝ E)) :
      ContinuousOn (fun p : ℝ × M ↦ mvfderiv I (h p.1) p.2 (fr j p.2)) S := by
    have hf0 := Riemannian.Tensor.contMDiffOn_chartLocalFrame (I := I) (n := 0) x₀ j
    rw [TangentBundle.trivializationAt_baseSet] at hf0
    exact (hh.contMDiffOn.contMDiffOn_mvfderiv_snd_apply hS
      (hf0.comp ((contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I)).contMDiffOn (s := S)) fun _ hp ↦ hp.2)
      (by simp)).continuousOn
  have hsum : ContinuousOn (fun p : ℝ × M ↦ ∑ i, (∑ j, ig p.2 i j *
      mvfderiv I (g p.1) p.2 (fr j p.2)) * mvfderiv I (f p.1) p.2 (fr i p.2)) S :=
    continuousOn_finsetSum _ fun i _ ↦ ContinuousOn.mul
      (continuousOn_finsetSum _ fun j _ ↦ (hG i j).mul (hmvf hg j)) (hmvf hf i)
  refine (hsum.continuousAt (hS.mem_nhds ⟨Set.mem_univ τ₀, mem_chart_source H x₀⟩)).congr ?_
  filter_upwards [hS.mem_nhds ⟨Set.mem_univ τ₀, mem_chart_source H x₀⟩] with p hp
  rw [TauCeti.Manifold.mgradient_def (f := g p.1),
    Riemannian.Tensor.rieszDual_eq_sum_chartLocalFrame (I := I) x₀ hp.2, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, TauCeti.Manifold.inner_mgradient]
  simp [fr, ig, Matrix.mulVec, dotProduct]

/-- Parametric time derivative of the Riemannian gradient `r ↦ mgradient I (u r) x`. -/
lemma hasDerivAt_mgradient_uncurry [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {u : ℝ → M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) 2 (Function.uncurry u)) (τ : ℝ) (x : M) :
    HasDerivAt (fun r ↦ mgradient I (u r) x)
      (mgradient I (fun y ↦ deriv (fun r ↦ u r y) τ) x) τ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hrep (f : M → ℝ) : mgradient I f x = ∑ i, mvfderiv I f x (b i) • b i := by
    conv_lhs => rw [← b.sum_repr' (mgradient I f x)]
    simp_rw [TauCeti.Manifold.inner_mgradient_right]
  simp_rw [hrep]
  exact HasDerivAt.fun_sum fun i _ ↦ (TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
    ((hu (τ, x)).of_le (by rw [minSmoothness_of_isRCLikeNormedField])) (b i)).smul_const (b i)

/-- Parametric time derivative of the Laplace–Beltrami operator `r ↦ Δ_M (u r) x`. -/
lemma hasDerivAt_laplaceBeltrami_uncurry [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {u : ℝ → M → ℝ}
    (hu : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u)) (τ : ℝ) (x : M) :
    HasDerivAt (fun r ↦ laplaceBeltrami I (u r) x)
      (laplaceBeltrami I (fun y ↦ deriv (fun r ↦ u r y) τ) x) τ := by
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  choose V hV_smooth hVx using fun i ↦ FiberBundle.exists_contMDiff_section_eq I E ∞ (b i)
  let W := fun i ↦ CovariantDerivative.leviCivitaConnection I M (V i) x (b i)
  have hL {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) : laplaceBeltrami I f x =
      ∑ i, (mvfderiv I (fun y ↦ mvfderiv I f y (V i y)) x (b i) - mvfderiv I f x (W i)) := by
    rw [laplaceBeltrami_eq_sum_hessian I f x b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [hVx i] using hessian_apply_eq_mvfderiv_sub x hf (V i) (V i)
      ((hV_smooth i x).mdifferentiableAt (by simp))
  rw [show (fun r ↦ laplaceBeltrami I (u r) x) = _ from funext fun r ↦
      hL (((hu.comp (contMDiff_const.prodMk contMDiff_id)) x).of_le (by simp)),
    hL (contMDiffAt_deriv_of_contMDiffAt_uncurry (hu (τ, x)) (by simp))]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.sub ?_
    (TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
      ((hu (τ, x)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp)) (W i))
  let h : ℝ → M → ℝ := fun r y ↦ mvfderiv I (u r) y (V i y)
  have hh_s : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry h) :=
    contMDiffOn_univ.1 (hu.contMDiffOn.contMDiffOn_mvfderiv_snd_apply isOpen_univ
      ((hV_smooth i).comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := I))).contMDiffOn (by simp))
  have h1 := TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
    ((hh_s (τ, x)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp)) (b i)
  rwa [show (fun y ↦ deriv (fun r ↦ h r y) τ) =
      fun y ↦ mvfderiv I (fun z ↦ deriv (fun r ↦ u r z) τ) y (V i y) from funext fun y ↦
    (TauCeti.Manifold.hasDerivAt_mvfderiv_apply (𝕜 := ℝ)
      ((hu (τ, y)).of_le (by rw [minSmoothness_of_isRCLikeNormedField]; simp)) (V i y)).deriv]
    at h1
end Helpers

/-! ### 1. Frobenius / Hilbert–Schmidt norm identity -/
section FrobeniusIdentity
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise Frobenius / Hilbert–Schmidt norm identity over an orthonormal tangent basis. -/
theorem sum_norm_sq_mvfderiv_eq_sum_norm_sq_mgradient {d : ℕ}
    {w : M → EuclideanSpace ℝ (Fin d)} {x : M}
    (hw : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) w x)
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x)) :
    ∑ i, ‖mvfderiv I w x (b i)‖ ^ 2 = ∑ ℓ : Fin d, ‖mgradient I (fun y ↦ w y ℓ) x‖ ^ 2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  simp_rw [show ∀ i, mvfderiv I w x (b i) ℓ = inner ℝ (b i) (mgradient I (fun y ↦ w y ℓ) x) from
    fun i ↦ by rw [TauCeti.Manifold.inner_mgradient_right]
               exact ((EuclideanSpace.proj (𝕜 := ℝ) ℓ).mvfderiv_comp_apply hw (b i)).symm]
  exact b.sum_sq_inner_right (mgradient I (fun y ↦ w y ℓ) x)

/-- Integrated Frobenius norm representation of `energyPhaseFunctional`. -/
theorem energyPhaseFunctional_eq_integral_frobenius [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {d : ℕ} {n : ℕ∞ω} (hn : n ≠ 0) {w : M → EuclideanSpace ℝ (Fin d)}
    (hw : MDifferentiable I 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) w) (γ : M ≃ₘ^n⟮I, I⟯ M)
    {ι : Type*} [Fintype ι] (b : ∀ x : M, OrthonormalBasis ι ℝ (TangentSpace I x)) :
    energyPhaseFunctional I M w γ =
      ∫ x, ∑ i, ‖mvfderiv I (w ∘ γ) x (b x i)‖ ^ 2 ∂TauCeti.riemannianVolume I M := by
  rw [energyPhaseFunctional_def]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
    (sum_norm_sq_mvfderiv_eq_sum_norm_sq_mgradient
      ((hw (γ x)).comp x (γ.mdifferentiable hn x)) (b x)).symm)
end FrobeniusIdentity

/-! ### 2. Fundamental lemma of the calculus of variations on `TM` -/
section FundamentalLemma

/-- Fundamental lemma of the calculus of variations on `TM`: a continuous fiberwise homogeneous
functional whose integral against every smooth vector field vanishes must vanish on `TM`. -/
theorem fundamental_lemma_calculus_of_variations_tangentBundle
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {φ : TangentBundle I M → ℝ} (hφ_cont : Continuous φ)
    (hφ_homog : ∀ (x : M) (X : TangentSpace I x) (c : ℝ),
      φ (TotalSpace.mk' E x (c • X)) = c * φ (TotalSpace.mk' E x X))
    (hφ_int : ∀ ν : (x : M) → TangentSpace I x, CMDiff ∞ (T% ν) →
      ∫ x, φ (TotalSpace.mk' E x (ν x)) ∂TauCeti.riemannianVolume I M = 0) :
    ∀ z : TangentBundle I M, φ z = 0 := by
  rintro ⟨x₀, X₀⟩; by_contra hne
  obtain ⟨ν₀, hν₀_smooth, hν₀x⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ X₀
  obtain ⟨ν₁, hν₁_smooth, hν₁_pos⟩ : ∃ ν₁ : (x : M) → TangentSpace I x,
      CMDiff ∞ (T% ν₁) ∧ 0 < φ (TotalSpace.mk' E x₀ (ν₁ x₀)) := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨fun x ↦ (-1 : ℝ) • ν₀ x, contMDiff_const.smul_section hν₀_smooth, ?_⟩
      rw [hφ_homog, hν₀x]; linarith
    · exact ⟨ν₀, hν₀_smooth, by simpa only [hν₀x] using hgt⟩
  obtain ⟨ρ, -, hρ_supp⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.mp
    ((isOpen_lt continuous_const (hφ_cont.comp hν₁_smooth.continuous)).mem_nhds hν₁_pos)
  let ν : (x : M) → TangentSpace I x := fun x ↦ ρ x • ν₁ x
  have hν_smooth : CMDiff ∞ (T% ν) := ρ.contMDiff.smul_section hν₁_smooth
  let g : M → ℝ := fun x ↦ φ (TotalSpace.mk' E x (ν x))
  have hg_eq (x : M) : g x = ρ x * φ (TotalSpace.mk' E x (ν₁ x)) := hφ_homog x (ν₁ x) (ρ x)
  have hg_cont : Continuous g := hφ_cont.comp hν_smooth.continuous
  have hg_nonneg (x : M) : 0 ≤ g x := by
    rw [hg_eq x]; by_cases hρx : ρ x = 0
    · simp [hρx]
    · exact mul_nonneg ρ.nonneg (le_of_lt (hρ_supp (subset_tsupport (ρ : M → ℝ) hρx)))
  have hl_eq := ofReal_integral_eq_lintegral_ofReal (integrable_cc (I := I) (M := M) hg_cont)
    (Filter.Eventually.of_forall hg_nonneg)
  rw [hφ_int ν hν_smooth, ENNReal.ofReal_zero] at hl_eq
  exact (TauCeti.lintegral_riemannianVolume_pos hg_cont
    ⟨x₀, by rw [hg_eq x₀, ρ.eq_one, one_mul]; exact hν₁_pos⟩).ne' hl_eq.symm
end FundamentalLemma

/-! ### 3. Orthogonal phase condition, matrix normal equation, and index-1 solvability -/
section OrthogonalPhase
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Quadratic expansion of `orthoPhaseFunctional` along `μ + τ • ν`. -/
theorem orthoPhaseFunctional_add_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w) (hFw : Continuous (F w))
    {μ ν : (x : M) → TangentSpace I x} (hμ : Continuous (T% μ)) (hν : Continuous (T% ν)) (τ : ℝ) :
    orthoPhaseFunctional I M F w (fun x ↦ μ x + τ • ν x) =
      orthoPhaseFunctional I M F w μ +
        τ * (2 * ∫ x, orthoPhaseFunc I F w μ (TotalSpace.mk' E x (ν x))
          ∂TauCeti.riemannianVolume I M) +
        τ ^ 2 * l2NormSqM I M (fun x ↦ mvfderiv I w x (ν x)) := by
  let a : M → V := fun x ↦ F w x + mvfderiv I w x (μ x)
  let b : M → V := fun x ↦ mvfderiv I w x (ν x)
  have ha_cont : Continuous a := hFw.add (continuous_mvfderiv_sec hw hμ)
  have hb_cont : Continuous b := continuous_mvfderiv_sec hw hν
  have ha_int : Integrable (fun x ↦ ‖a x‖ ^ 2) (TauCeti.riemannianVolume I M) :=
    integrable_cc (I := I) (M := M) (by fun_prop)
  have hab_int := integrable_cc (I := I) (M := M) (ha_cont.inner hb_cont)
  have hb_int : Integrable (fun x ↦ ‖b x‖ ^ 2) (TauCeti.riemannianVolume I M) :=
    integrable_cc (I := I) (M := M) (by fun_prop)
  have hpt (x : M) : ‖F w x + mvfderiv I w x (μ x + τ • ν x)‖ ^ 2 =
      ‖a x‖ ^ 2 + (2 * τ) * inner ℝ (a x) (b x) + τ ^ 2 * ‖b x‖ ^ 2 := by
    rw [show F w x + mvfderiv I w x (μ x + τ • ν x) = a x + τ • b x by
        rw [map_add, map_smul, ← add_assoc],
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]; ring_nf; rw [sq_abs]
  have hadd1 := integral_add (ha_int.add (hab_int.const_mul (2 * τ))) (hb_int.const_mul (τ ^ 2))
  have hadd2 := integral_add ha_int (hab_int.const_mul (2 * τ))
  simp only [Pi.add_apply, integral_const_mul] at hadd1 hadd2
  simp only [orthoPhaseFunctional_def, l2NormSqM_def, orthoPhaseFunc_apply]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), hadd1, hadd2]; ring

/-- First variation of `orthoPhaseFunctional` along `μ + τ • ν` at `τ = 0`. -/
theorem hasDerivAt_orthoPhaseFunctional {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (F : (M → V) → (M → V)) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w) (hFw : Continuous (F w))
    {μ ν : (x : M) → TangentSpace I x} (hμ : Continuous (T% μ)) (hν : Continuous (T% ν)) :
    HasDerivAt (fun τ : ℝ ↦ orthoPhaseFunctional I M F w (fun x ↦ μ x + τ • ν x))
      (2 * ∫ x, orthoPhaseFunc I F w μ (TotalSpace.mk' E x (ν x))
        ∂TauCeti.riemannianVolume I M) 0 := by
  rw [show (fun τ : ℝ ↦ orthoPhaseFunctional I M F w (fun x ↦ μ x + τ • ν x)) = _ from
    funext (orthoPhaseFunctional_add_smul I M F hw hFw hμ hν)]; exact hasDerivAt_quad _ _ _

/-- Global minimality of `orthoPhaseFunctional` when `orthoPhaseFunc I F w μ` vanishes on `TM`. -/
theorem orthoPhaseFunctional_le_of_orthoPhaseFunc_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : (M → V) → (M → V)) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w)
    (hFw : Continuous (F w)) {μ ν : (x : M) → TangentSpace I x} (hμ : Continuous (T% μ))
    (hν : Continuous (T% ν)) (hcond : ∀ z : TangentBundle I M, orthoPhaseFunc I F w μ z = 0) :
    orthoPhaseFunctional I M F w μ ≤ orthoPhaseFunctional I M F w ν := by
  simp only [orthoPhaseFunctional_def, l2NormSqM_def]; refine integral_mono
    (integrable_cc (I := I) (M := M) ((hFw.add (continuous_mvfderiv_sec hw hμ)).norm.pow 2))
    (integrable_cc (I := I) (M := M) ((hFw.add (continuous_mvfderiv_sec hw hν)).norm.pow 2))
    fun x ↦ ?_
  have horth : inner ℝ (F w x + mvfderiv I w x (μ x)) (mvfderiv I w x (ν x - μ x)) = 0 := by
    simpa only [orthoPhaseFunc_apply] using hcond (TotalSpace.mk' E x (ν x - μ x))
  rw [show F w x + mvfderiv I w x (ν x) =
      (F w x + mvfderiv I w x (μ x)) + mvfderiv I w x (ν x - μ x) by rw [map_sub]; abel,
    norm_add_sq_real (F w x + mvfderiv I w x (μ x)), horth]
  nlinarith [sq_nonneg ‖mvfderiv I w x (ν x - μ x)‖]

end OrthogonalPhase

section OrthogonalStationarity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [T2Space M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Stationarity of `τ ↦ ρ₁(w, μ + τ ν)` at `τ = 0` over smooth vector fields `ν` is equivalent
to pointwise vanishing of `orthoPhaseFunc I F w μ` on `TM`. -/
theorem orthoPhaseFunctional_stationary_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (F : (M → V) → (M → V)) {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) 1 w)
    (hFw : Continuous (F w)) {μ : (x : M) → TangentSpace I x} (hμ : Continuous (T% μ)) :
    (∀ ν : (x : M) → TangentSpace I x, CMDiff ∞ (T% ν) →
      HasDerivAt (fun τ : ℝ ↦ orthoPhaseFunctional I M F w (fun x ↦ μ x + τ • ν x)) 0 0) ↔
      ∀ z : TangentBundle I M, orthoPhaseFunc I F w μ z = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨fun hstat ↦ ?_, fun hzero ν hν ↦ ?_⟩
  · have h1 : Continuous (fun z : TangentBundle I M ↦ modifiedEvolutionOp I F w μ z.1) := by
      rw [show (fun z : TangentBundle I M ↦ modifiedEvolutionOp I F w μ z.1) =
          (fun x ↦ F w x + mvfderiv I w x (μ x)) ∘ (fun z : TangentBundle I M ↦ z.1) from
        funext fun z ↦ modifiedEvolutionOp_apply I F w μ z.1]
      exact (hFw.add (continuous_mvfderiv_sec hw hμ)).comp
        (FiberBundle.continuous_proj E (TangentSpace I))
    have hcont : Continuous (orthoPhaseFunc I F w μ) := by
      rw [show orthoPhaseFunc I F w μ = fun z ↦
          inner ℝ (modifiedEvolutionOp I F w μ z.1) (mvfderiv I w z.1 z.2) from
        funext (orthoPhaseFunc_def I F w μ)]
      exact h1.inner (hw.contMDiff_mvfderiv_apply (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous
    refine fundamental_lemma_calculus_of_variations_tangentBundle hcont
      (fun x X c ↦ by simp only [orthoPhaseFunc_apply, map_smul, real_inner_smul_right])
      fun ν hν ↦ ?_
    linarith [(hstat ν hν).unique (hasDerivAt_orthoPhaseFunctional I M F hw hFw hμ hν.continuous)]
  · simpa only [hzero, integral_zero, mul_zero] using
      hasDerivAt_orthoPhaseFunctional I M F hw hFw hμ hν.continuous

end OrthogonalStationarity

section BasisMatrixRepresentation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

/-- Along an `IsFreezingSolution`, `orthoPhaseFunc I F (v t) (μ t) (TotalSpace.mk' E x X) = 0`
is equivalent to `⟨∂ₜ v(t, x), ∂ₓ v(t, x) X⟩ = 0`. -/
theorem orthoPhaseFunc_eq_zero_iff_inner_deriv {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ∞ω} {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ}
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S) (x : M) (X : TangentSpace I x) :
    orthoPhaseFunc I F (v t) (μ t) (TotalSpace.mk' E x X) = 0 ↔
      inner ℝ (deriv (fun s ↦ v s x) t) (mvfderiv I (v t) x X) = 0 := by
  rw [orthoPhaseFunc_apply, (((isFreezingSolution_iff I).mp hsol).2.2 t ht x).1.deriv]

/-- Matrix representation of $\partial_x v(x) : T_x M \to \mathbb{R}^d$ in a basis `b`. -/
def spatialJacobianMatrix {d p : ℕ} {x : M} (b : Module.Basis (Fin p) ℝ (TangentSpace I x))
    (v : M → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin p) ℝ :=
  Matrix.of fun ℓ j ↦ mvfderiv I v x (b j) ℓ

/-- Explicit defining formula for `spatialJacobianMatrix`. -/
theorem spatialJacobianMatrix_def {d p : ℕ} {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) (v : M → EuclideanSpace ℝ (Fin d)) :
    spatialJacobianMatrix I b v = Matrix.of fun ℓ j ↦ mvfderiv I v x (b j) ℓ := by rfl

/-- Entrywise evaluation of `spatialJacobianMatrix`. -/
@[simp, grind =] theorem spatialJacobianMatrix_apply {d p : ℕ} {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) (v : M → EuclideanSpace ℝ (Fin d))
    (ℓ : Fin d) (j : Fin p) : spatialJacobianMatrix I b v ℓ j = mvfderiv I v x (b j) ℓ := by rfl

private lemma mvfderiv_coord_eq_mulVec {d p : ℕ} {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) (v : M → EuclideanSpace ℝ (Fin d))
    (X : TangentSpace I x) : (fun ℓ : Fin d ↦ mvfderiv I v x X ℓ) =
      (spatialJacobianMatrix I b v).mulVec (b.equivFun X) := by
  ext ℓ; change EuclideanSpace.proj (𝕜 := ℝ) ℓ (mvfderiv I v x X) = _
  conv_lhs => rw [← b.sum_equivFun X, map_sum, map_sum]
  simp only [Matrix.mulVec, dotProduct, spatialJacobianMatrix_apply]; refine Finset.sum_congr rfl
    fun j _ ↦ by rw [map_smul, map_smul, EuclideanSpace.coe_proj, smul_eq_mul, mul_comm]

private lemma forall_inner_mvfderiv_eq_zero_iff_mulVec {d p : ℕ} {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x))
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v vHat : M → EuclideanSpace ℝ (Fin d)) (μx : TangentSpace I x) :
    (∀ X : TangentSpace I x, inner ℝ (F v x + mvfderiv I v x μx) (mvfderiv I vHat x X) = 0) ↔
      ((spatialJacobianMatrix I b vHat)ᵀ * spatialJacobianMatrix I b v).mulVec
        (b.equivFun μx) = -((spatialJacobianMatrix I b vHat)ᵀ.mulVec (fun ℓ ↦ F v x ℓ)) := by
  set y : EuclideanSpace ℝ (Fin d) := F v x + mvfderiv I v x μx
  have hbasis : (∀ X : TangentSpace I x, inner ℝ y (mvfderiv I vHat x X) = 0) ↔
      ∀ j : Fin p, inner ℝ y (mvfderiv I vHat x (b j)) = 0 :=
    ⟨fun h j ↦ h (b j), fun h X ↦ by
      rw [← b.sum_equivFun X, map_sum, inner_sum]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [map_smul, real_inner_smul_right, h j, mul_zero]⟩
  have hcoord (j : Fin p) : inner ℝ y (mvfderiv I vHat x (b j)) =
      ((spatialJacobianMatrix I b vHat)ᵀ.mulVec (fun ℓ ↦ y ℓ)) j := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, spatialJacobianMatrix_apply]
  rw [hbasis]; simp_rw [hcoord]; rw [← funext_iff]
  change (spatialJacobianMatrix I b vHat)ᵀ.mulVec (fun ℓ ↦ y ℓ) = 0 ↔ _
  rw [show (fun ℓ ↦ y ℓ) =
        (fun ℓ ↦ F v x ℓ) + (spatialJacobianMatrix I b v).mulVec (b.equivFun μx) by
      rw [← mvfderiv_coord_eq_mulVec I b v μx]; rfl,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, add_comm, add_eq_zero_iff_eq_neg]

/-- Equivalence of the orthogonal phase condition at `x` with the normal system
`(Aᵀ * A) *ᵥ (b.equivFun (μ x)) = -(Aᵀ *ᵥ F(v)(x))` in a basis `b` of $T_x M$. -/
theorem orthoPhaseFunc_eq_zero_iff_matrix_mulVec {d p : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x) {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) :
    (∀ X : TangentSpace I x, orthoPhaseFunc I F v μ (TotalSpace.mk' E x X) = 0) ↔
      ((spatialJacobianMatrix I b v)ᵀ * spatialJacobianMatrix I b v).mulVec
        (b.equivFun (μ x)) = -((spatialJacobianMatrix I b v)ᵀ.mulVec (fun ℓ ↦ F v x ℓ)) := by
  simp_rw [orthoPhaseFunc_apply]; exact forall_inner_mvfderiv_eq_zero_iff_mulVec I b F v v (μ x)

/-- Positive definiteness of `Aᵀ * A` for `A = spatialJacobianMatrix I b v` is equivalent to
injectivity (maximum rank) of `mvfderiv I v x`. -/
theorem posDef_transpose_mul_spatialJacobianMatrix_iff {d p : ℕ}
    (v : M → EuclideanSpace ℝ (Fin d)) {x : M} (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) :
    ((spatialJacobianMatrix I b v)ᵀ * spatialJacobianMatrix I b v).PosDef ↔
      Function.Injective (mvfderiv I v x) := by
  set A := spatialJacobianMatrix I b v
  have hinj_equiv : Function.Injective A.mulVec ↔ Function.Injective (mvfderiv I v x) :=
    ⟨fun hA X₁ X₂ hX ↦ b.equivFun.injective (hA <| by
        rw [← mvfderiv_coord_eq_mulVec I b v X₁, ← mvfderiv_coord_eq_mulVec I b v X₂, hX]),
      fun hv c₁ c₂ hc ↦ by
        have hcoord : (fun ℓ ↦ mvfderiv I v x (b.equivFun.symm c₁) ℓ) =
            (fun ℓ ↦ mvfderiv I v x (b.equivFun.symm c₂) ℓ) := by
          simpa only [mvfderiv_coord_eq_mulVec I b v, b.equivFun.apply_symm_apply] using hc
        exact b.equivFun.symm.injective (hv (PiLp.ext fun ℓ ↦ congr_fun hcoord ℓ))⟩
  rw [← hinj_equiv]; refine ⟨fun hpos c₁ c₂ hc ↦ hpos.mulVec_injective ?_, fun hA ↦ ?_⟩
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hc]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self A, fun c hc ↦ ?_⟩
    obtain ⟨ℓ₀, hℓ₀⟩ := Function.ne_iff.mp
      (show A.mulVec c ≠ 0 from fun h0 ↦ hc (hA (by rwa [Matrix.mulVec_zero])))
    rw [show star c ⬝ᵥ ((Aᵀ * A) *ᵥ c) = ∑ ℓ : Fin d, (A.mulVec c ℓ) ^ 2 by
      rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct]
      exact Finset.sum_congr rfl fun ℓ _ ↦ (sq (A.mulVec c ℓ)).symm]
    exact Finset.sum_pos' (fun ℓ _ ↦ sq_nonneg _) ⟨ℓ₀, Finset.mem_univ ℓ₀, sq_pos_of_ne_zero hℓ₀⟩

/-- Coordinate-free index-$1$ unique solvability of the orthogonal phase condition whenever
`mvfderiv I v x` is injective. -/
theorem existsUnique_orthoPhaseFunc_eq_zero [FiniteDimensional ℝ E] {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (F : (M → V) → (M → V)) (v : M → V) {x : M}
    (hinj : Function.Injective (mvfderiv I v x)) : ∃! μx : TangentSpace I x,
      ∀ X : TangentSpace I x, inner ℝ (F v x + mvfderiv I v x μx) (mvfderiv I v x X) = 0 := by
  let K : Submodule ℝ V := LinearMap.range (mvfderiv I v x).toLinearMap
  have _ : FiniteDimensional ℝ (TangentSpace I x) := by change FiniteDimensional ℝ E; infer_instance
  have _ : FiniteDimensional ℝ K := Module.Finite.range (mvfderiv I v x).toLinearMap
  have _ : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  have _ : K.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace K
  let w : V := K.starProjection (-F v x)
  obtain ⟨μx, hμx⟩ : ∃ μx : TangentSpace I x, mvfderiv I v x μx = w :=
    K.starProjection_apply_mem (-F v x)
  have horth_mem : -F v x - w ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (-F v x)
  have hμx_orth (X : TangentSpace I x) :
      inner ℝ (F v x + mvfderiv I v x μx) (mvfderiv I v x X) = 0 := by
    have h0 : inner ℝ (-F v x - w) (mvfderiv I v x X) = 0 :=
      (Submodule.mem_orthogonal' K (-F v x - w)).mp horth_mem _ ⟨X, rfl⟩
    rw [show F v x + mvfderiv I v x μx = -(-F v x - w) by rw [hμx]; abel, inner_neg_left, h0,
      neg_zero]
  refine ⟨μx, hμx_orth, fun μy hμy ↦ ?_⟩
  dsimp only at hμy
  have hdiff : inner ℝ (mvfderiv I v x (μy - μx)) (mvfderiv I v x (μy - μx)) = 0 :=
    calc inner ℝ (mvfderiv I v x (μy - μx)) (mvfderiv I v x (μy - μx))
        = inner ℝ ((F v x + mvfderiv I v x μy) - (F v x + mvfderiv I v x μx))
            (mvfderiv I v x (μy - μx)) := by
          rw [show (F v x + mvfderiv I v x μy) - (F v x + mvfderiv I v x μx) =
            mvfderiv I v x (μy - μx) by rw [map_sub]; abel]
      _ = 0 := by rw [inner_sub_left, hμy (μy - μx), hμx_orth (μy - μx), sub_zero]
  have hzero : mvfderiv I v x (μy - μx) = 0 := inner_self_eq_zero.mp hdiff
  rw [← map_zero (mvfderiv I v x)] at hzero; exact sub_eq_zero.mp (hinj hzero)
end BasisMatrixRepresentation

/-! ### 4. Fixed phase condition, hidden index-2 solvability, and constraint propagation -/
section FixedPhase

/-- Realization of any smooth vector field on a compact boundaryless smooth manifold as the
initial velocity at `τ = 0` of a jointly smooth path of diffeomorphisms starting at `1`. -/
theorem exists_diffeomorph_path_of_vectorField
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [CompactSpace M] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
    (ν : (x : M) → TangentSpace I x) (hν : CMDiff ∞ (T% ν)) :
    ∃ γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, γ 0 = 1 ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2) ∧
      ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ τ x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x)) := by
  have hcomplete := TauCeti.isCompleteVectorField_of_compactSpace (hν.of_le (by simp))
  let γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M := fun τ ↦
    TauCeti.globalFlowDiffeomorph (n := ⊤) hcomplete le_top hν τ
  refine ⟨γ, Diffeomorph.ext fun x ↦ by
      simp only [γ, TauCeti.globalFlowDiffeomorph_apply, Flow.map_zero_apply,
        Diffeomorph.one_apply],
    (TauCeti.contMDiff_globalFlow_uncurry (n := ⊤) hcomplete le_top hν).congr fun p ↦ by
      simp only [γ, TauCeti.globalFlowDiffeomorph_apply], fun x ↦ ?_⟩
  have hc := TauCeti.isMIntegralCurve_globalFlow (hν.of_le (by simp)) hcomplete x 0
  have hgen : ∀ (y : M) (_ : y = x),
      HasMFDerivAt 𝓘(ℝ, ℝ) I
        (fun τ ↦ (TauCeti.globalFlow ν (hν.of_le (by simp)) hcomplete).toFun τ x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ν y)) →
      HasMFDerivAt 𝓘(ℝ, ℝ) I
        (fun τ ↦ (TauCeti.globalFlow ν (hν.of_le (by simp)) hcomplete).toFun τ x) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x)) := by rintro y rfl h; exact h
  refine (hgen _ (Flow.map_zero_apply _ x) hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ ?_)
  simp only [γ, TauCeti.globalFlowDiffeomorph_apply]

section FixedVariational
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- First variation of `fixedPhaseFunctional` along a jointly `C¹` path `γ` with `γ 0 = 1`. -/
theorem hasDerivAt_fixedPhaseFunctional {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ∞ω} {w vHat : M → V} (hw : Continuous w) (hvHat : ContMDiff I 𝓘(ℝ, V) 1 vHat)
    {γ : ℝ → M ≃ₘ^n⟮I, I⟯ M} (hγ : ContMDiff (𝓘(ℝ, ℝ).prod I) I 1 (fun p : ℝ × M ↦ γ p.1 p.2))
    (hγ0 : γ 0 = 1) {ν : (x : M) → TangentSpace I x}
    (hν : ∀ x : M, HasMFDerivAt 𝓘(ℝ, ℝ) I (fun τ ↦ γ τ x) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (ν x))) :
    HasDerivAt (fun τ ↦ fixedPhaseFunctional I M w vHat (γ τ))
      (-2 * ∫ x, fixedPhaseConstraint I w vHat (TotalSpace.mk' E x (ν x))
        ∂TauCeti.riemannianVolume I M) 0 := by
  let Γ : ℝ × M → M := fun p ↦ γ p.1 p.2
  let vel : (τ : ℝ) → (x : M) → TangentSpace I (γ τ x) :=
    fun τ x ↦ mfderiv (𝓘(ℝ, ℝ).prod I) I Γ (τ, x) ((1 : ℝ), (0 : E))
  let F : ℝ → M → ℝ := fun τ x ↦ ‖w x - vHat (γ τ x)‖ ^ 2
  let F' : ℝ → M → ℝ := fun τ x ↦
    -2 * inner ℝ (w x - vHat (γ τ x)) (mvfderiv I vHat (γ τ x) (vel τ x))
  have hsub_cont : Continuous (fun p : ℝ × M ↦ w p.2 - vHat (Γ p)) :=
    (hw.comp continuous_snd).sub (hvHat.continuous.comp hγ.continuous)
  have hmvf_cont : Continuous (fun p : ℝ × M ↦ mvfderiv I vHat (Γ p) (vel p.1 p.2)) :=
    (hvHat.contMDiff_mvfderiv_apply (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous.comp
      (TauCeti.Manifold.contMDiff_mfderiv_apply_one_zero hγ
        (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous
  have hdiff (τ : ℝ) (x : M) : HasDerivAt (fun s ↦ F s x) (F' τ x) τ := by
    have hcomp := TauCeti.Manifold.hasDerivAt_comp_curve
      ((hvHat (γ τ x)).mdifferentiableAt one_ne_zero) (hasMFDerivAt_path_at hγ τ x)
    refine ((hasDerivAt_const τ (w x)).sub hcomp).norm_sq.congr_deriv ?_
    simp only [F', Pi.sub_apply, Function.comp_apply, zero_sub, inner_neg_right, vel, Γ]; ring
  have hder := hasDerivAt_integral_of_cont (I := I) (M := M)
    (by fun_prop : Continuous (Function.uncurry F))
    (continuous_const.mul (hsub_cont.inner hmvf_cont)) hdiff
  rw [show (fun τ ↦ fixedPhaseFunctional I M w vHat (γ τ)) = fun τ ↦
      ∫ x, F τ x ∂TauCeti.riemannianVolume I M from funext fun τ ↦ by
    simp only [fixedPhaseFunctional_def, l2NormSqM_def, F]]
  refine hder.congr_deriv ?_
  have hpt0 (x : M) : F' 0 x = -2 * fixedPhaseConstraint I w vHat (TotalSpace.mk' E x (ν x)) := by
    have hx0 : γ 0 x = x := by rw [hγ0, Diffeomorph.one_apply]
    have h1 := DFunLike.congr_fun
      ((hasMFDerivAt_path_at hγ 0 x).mfderiv.symm.trans (hν x).mfderiv) (1 : ℝ)
    have hv0 : tangentSpaceCast I (γ 0 x) x (vel 0 x) = ν x :=
      tangentSpaceCast_eq_of_eq hx0 (vel 0 x) (ν x) h1
    have hgen : ∀ (y : M) (_ : y = x) (v : TangentSpace I y),
        inner ℝ (w x - vHat y) (mvfderiv I vHat y v) =
          inner ℝ (w x - vHat x) (mvfderiv I vHat x (tangentSpaceCast I y x v)) := by
      rintro y rfl v; rfl
    simp only [F', fixedPhaseConstraint_apply]; rw [hgen (γ 0 x) hx0 (vel 0 x), hv0]
  simp_rw [hpt0, integral_const_mul]

end FixedVariational

section FixedStationarity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Stationarity of `τ ↦ ρ₂(w, v̂, γ(τ))` at `γ 0 = 1` over smooth paths `γ` is equivalent to
pointwise vanishing of `fixedPhaseConstraint I w vHat` on `TM`. -/
theorem fixedPhaseFunctional_stationary_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w vHat : M → V} (hw : Continuous w)
    (hvHat : ContMDiff I 𝓘(ℝ, V) 1 vHat) :
    (∀ γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, γ 0 = 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2) →
      HasDerivAt (fun τ ↦ fixedPhaseFunctional I M w vHat (γ τ)) 0 0) ↔
      ∀ z : TangentBundle I M, fixedPhaseConstraint I w vHat z = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  refine ⟨fun hstat ↦ ?_, fun hzero γ hγ0 hγs ↦ ?_⟩
  · have hcont : Continuous (fixedPhaseConstraint I w vHat) := by
      have h1 := (hw.comp (FiberBundle.continuous_proj E (TangentSpace I))).sub
        (hvHat.continuous.comp (FiberBundle.continuous_proj E (TangentSpace I)))
      rw [show fixedPhaseConstraint I w vHat = fun z ↦
          inner ℝ (w z.1 - vHat z.1) (mvfderiv I vHat z.1 z.2) from
        funext (fixedPhaseConstraint_def I w vHat)]
      exact h1.inner (hvHat.contMDiff_mvfderiv_apply (by simp : (0 : ℕ∞ω) + 1 ≤ 1)).continuous
    refine fundamental_lemma_calculus_of_variations_tangentBundle hcont
      (fun x X c ↦ by simp only [fixedPhaseConstraint_apply, map_smul, real_inner_smul_right])
      fun ν hν ↦ ?_
    obtain ⟨γ, hγ0, hγs, hγv⟩ := exists_diffeomorph_path_of_vectorField ν hν
    linarith [(hstat γ hγ0 hγs).unique
      (hasDerivAt_fixedPhaseFunctional I M hw hvHat (hγs.of_le (by simp)) hγ0 hγv)]
  · simpa only [hzero, integral_zero, mul_zero] using hasDerivAt_fixedPhaseFunctional I M hw hvHat
      (hγs.of_le (by simp)) hγ0 (hasMFDerivAt_path_zero (hγs.of_le (by simp)) hγ0)

/-- A local minimum of `γ ↦ ρ₂(w, v̂, γ)` at `γ = 1` along every smooth diffeomorphism path
satisfies `fixedPhaseConstraint I w vHat z = 0` on `TM`. -/
theorem fixedPhaseConstraint_eq_zero_of_isLocalMin {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {w vHat : M → V} (hw : Continuous w)
    (hvHat : ContMDiff I 𝓘(ℝ, V) 1 vHat)
    (hmin : ∀ γ : ℝ → M ≃ₘ^∞⟮I, I⟯ M, γ 0 = 1 →
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ γ p.1 p.2) →
      IsLocalMin (fun τ ↦ fixedPhaseFunctional I M w vHat (γ τ)) 0) :
    ∀ z : TangentBundle I M, fixedPhaseConstraint I w vHat z = 0 := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
  exact (fixedPhaseFunctional_stationary_iff I M hw hvHat).1 fun γ hγ0 hγs ↦
    (hasDerivAt_fixedPhaseFunctional I M hw hvHat (hγs.of_le (by simp)) hγ0
      (hasMFDerivAt_path_zero (hγs.of_le (by simp)) hγ0)
      ).differentiableAt.hasDerivAt.congr_deriv (hmin γ hγ0 hγs).deriv_eq_zero

end FixedStationarity

section FixedHiddenAndPropagation
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]

private lemma hasDerivAt_fixedPhaseConstraint {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ∞ω} {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ}
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S)
    (vHat : M → V) (z : TangentBundle I M) :
    HasDerivAt (fun s ↦ fixedPhaseConstraint I (v s) vHat z)
      (fixedPhaseHiddenFunc I F (v t) vHat (μ t) z) t := by
  obtain ⟨_, _, hderiv⟩ := (isFreezingSolution_iff I).mp hsol
  have hv_der : HasDerivAt (fun s ↦ v s z.1 - vHat z.1)
      (modifiedEvolutionOp I F (v t) (μ t) z.1) t := by
    rw [modifiedEvolutionOp_apply]; exact (hderiv t ht z.1).1.sub_const (vHat z.1)
  simpa only [fixedPhaseConstraint_def, fixedPhaseHiddenFunc_def, inner_zero_right, zero_add,
    add_zero] using HasDerivAt.inner ℝ hv_der (hasDerivAt_const t (mvfderiv I vHat z.1 z.2))

/-- Hidden index-$2$ fixed phase constraint obtained by differentiating
`fixedPhaseConstraint I (v t) vHat z = 0` along an `IsFreezingSolution`. -/
theorem fixedPhaseHiddenFunc_eq_zero_of_isFreezingSolution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ∞ω} {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x} {u₀ : M → V} {S : Set ℝ}
    (hsol : IsFreezingSolution I F v g μ u₀ S) {t : ℝ} (ht : t ∈ S)
    (ht_u : UniqueDiffWithinAt ℝ S t) {vHat : M → V} {z : TangentBundle I M}
    (hconst : ∀ s ∈ S, fixedPhaseConstraint I (v s) vHat z = 0) :
    fixedPhaseHiddenFunc I F (v t) vHat (μ t) z = 0 := by
  have hinner := (hasDerivAt_fixedPhaseConstraint I hsol ht vHat z).hasDerivWithinAt (s := S)
  have h0 : HasDerivWithinAt (fun s ↦ fixedPhaseConstraint I (v s) vHat z) 0 S t :=
    (hasDerivWithinAt_const t S (0 : ℝ)).congr (fun s hs ↦ hconst s hs) (hconst t ht)
  exact (hinner.derivWithin ht_u).symm.trans (h0.derivWithin ht_u)

/-- Equivalence of the hidden index-$2$ fixed phase condition at `x` with the linear system
`(Âᵀ * A) *ᵥ (b.equivFun (μ x)) = -(Âᵀ *ᵥ F(v)(x))` in a basis `b` of $T_x M$. -/
theorem fixedPhaseHiddenFunc_eq_zero_iff_matrix_mulVec {d p : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v vHat : M → EuclideanSpace ℝ (Fin d)) (μ : (x : M) → TangentSpace I x) {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x)) :
    (∀ X : TangentSpace I x, fixedPhaseHiddenFunc I F v vHat μ (TotalSpace.mk' E x X) = 0) ↔
      ((spatialJacobianMatrix I b vHat)ᵀ * spatialJacobianMatrix I b v).mulVec
        (b.equivFun (μ x)) = -((spatialJacobianMatrix I b vHat)ᵀ.mulVec (fun ℓ ↦ F v x ℓ)) := by
  simp_rw [fixedPhaseHiddenFunc_apply]
  exact forall_inner_mvfderiv_eq_zero_iff_mulVec I b F v vHat (μ x)

/-- Index-$2$ unique solvability of the hidden fixed phase condition whenever `Aᵀ * Â` is
invertible (`IsUnit`). -/
theorem existsUnique_fixedPhaseHiddenFunc_eq_zero {d p : ℕ}
    (F : (M → EuclideanSpace ℝ (Fin d)) → (M → EuclideanSpace ℝ (Fin d)))
    (v vHat : M → EuclideanSpace ℝ (Fin d)) {x : M}
    (b : Module.Basis (Fin p) ℝ (TangentSpace I x))
    (hunit : IsUnit ((spatialJacobianMatrix I b v)ᵀ * spatialJacobianMatrix I b vHat)) :
    ∃! μx : TangentSpace I x,
      ∀ X : TangentSpace I x, inner ℝ (F v x + mvfderiv I v x μx) (mvfderiv I vHat x X) = 0 := by
  set A := spatialJacobianMatrix I b v
  set AHat := spatialJacobianMatrix I b vHat
  obtain ⟨U, hU⟩ : IsUnit (AHatᵀ * A) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hunit ⊢
    rwa [← Matrix.det_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  let rhs : Fin p → ℝ := -(AHatᵀ.mulVec (fun ℓ ↦ F v x ℓ))
  let c₀ : Fin p → ℝ := (↑U⁻¹ : Matrix (Fin p) (Fin p) ℝ).mulVec rhs
  refine ⟨b.equivFun.symm c₀, ?_, fun μy hμy ↦ ?_⟩
  · dsimp only; rw [forall_inner_mvfderiv_eq_zero_iff_mulVec I b F v vHat,
      b.equivFun.apply_symm_apply]; change (AHatᵀ * A).mulVec c₀ = rhs
    rw [← hU, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  · dsimp only at hμy; rw [forall_inner_mvfderiv_eq_zero_iff_mulVec I b F v vHat] at hμy
    apply b.equivFun.injective; rw [b.equivFun.apply_symm_apply]
    calc b.equivFun μy = ((↑U⁻¹ : Matrix (Fin p) (Fin p) ℝ) *
          (U : Matrix (Fin p) (Fin p) ℝ)).mulVec (b.equivFun μy) := by
            rw [Units.inv_mul, Matrix.one_mulVec]
      _ = (↑U⁻¹ : Matrix (Fin p) (Fin p) ℝ).mulVec ((AHatᵀ * A).mulVec (b.equivFun μy)) := by
            rw [← Matrix.mulVec_mulVec, hU]
      _ = c₀ := by rw [hμy]

/-- Automatic satisfaction of the fixed phase algebraic constraint when `v = vHat`. -/
@[simp, grind =]
theorem fixedPhaseConstraint_self_eq_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (u₀ : M → V) (z : TangentBundle I M) :
    fixedPhaseConstraint I u₀ u₀ z = 0 := by
  rw [fixedPhaseConstraint_def, sub_self, inner_zero_left]

/-- Propagation of the fixed phase constraint on any convex time set `S ∋ 0` along a Freezing
solution satisfying `fixedPhaseHiddenFunc = 0`. -/
theorem fixedPhaseConstraint_eq_zero_of_hidden {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ∞ω} {F : (M → V) → (M → V)} {v : ℝ → M → V}
    {g : ℝ → M ≃ₘ^n⟮I, I⟯ M} {μ : ℝ → (x : M) → TangentSpace I x} {u₀ vHat : M → V} {S : Set ℝ}
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hsol : IsFreezingSolution I F v g μ u₀ S)
    {z : TangentBundle I M} (hinit : fixedPhaseConstraint I u₀ vHat z = 0)
    (hhidden : ∀ t ∈ S, fixedPhaseHiddenFunc I F (v t) vHat (μ t) z = 0) :
    ∀ t ∈ S, fixedPhaseConstraint I (v t) vHat z = 0 := fun t ht ↦ by
  have hder (s : ℝ) (hs : s ∈ S) : HasDerivAt (fun r ↦ fixedPhaseConstraint I (v r) vHat z) 0 s :=
    by simpa only [hhidden s hs] using hasDerivAt_fixedPhaseConstraint I hsol hs vHat z
  rw [eq_zero_val_of_hasDerivAt_zero_on_convex hS h0 hder ht,
    ((isFreezingSolution_iff I).mp hsol).1, hinit]
end FixedHiddenAndPropagation
end FixedPhase
end
end Papers.arxiv_2607_06536
