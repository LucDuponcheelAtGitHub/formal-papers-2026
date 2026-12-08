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

public import Papers.arxiv_2606_03983.Prerequisites.Geometry.DifferentialGeometry.GeneralizedRicciSoliton
public import Papers.arxiv_2606_03983.Completeness
public import Papers.arxiv_2606_03983.CylindricalCurvature
public import Papers.arxiv_2606_03983.CylindricalMaxwell
public import Papers.arxiv_2606_03983.ExplicitIntegration

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Connected.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Closed
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Ricci

/-!
# Global Manifold Bridge and Classification (`Theorem 1.1`)

Bridges the reduced radial ODE/profile analysis of `arXiv:2606.03983` with full smooth oriented
three-dimensional Riemannian manifolds `(ℝ³, g)` built via `cartCylMetric` and `SolitonManifold`:

1. **Global cylindrical generalized Ricci soliton equivalence (`Sections 3.1–3.4`)**:
   `isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff`.
2. **Global explicit solitons and classification (`Theorem 1.1`)**: `solitonThreeForm`,
   `solitonPotential`, `isSteadyGradientGeneralizedRicciSoliton_soliton`,
   `dilatonFunctional_soliton_eq`, `classification_diagonal_cylindrical_soliton`,
   `theorem_main_global`, and `h_eq_zero_of_const_potential`.
-/

public section

open Bundle CovariantDerivative Filter Manifold MeasureTheory Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

namespace Papers.arxiv_2606_03983

local notation "R3" => ℝ × ℝ × ℝ
local notation "J3" => 𝓘(ℝ, ℝ × ℝ × ℝ)

local instance instT2SpaceWithMetricR3Bridge
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    T2Space (TauCeti.WithMetric g) :=
  (TauCeti.WithMetric.homeomorph _).symm.t2Space

local instance instPreconnectedSpaceWithMetricR3Bridge
    {g : ContMDiffRiemannianMetric 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (ℝ × ℝ × ℝ)
      (fun x : ℝ × ℝ × ℝ ↦ TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) x)} :
    PreconnectedSpace (TauCeti.WithMetric g) :=
  ⟨by
    rw [← (TauCeti.WithMetric.homeomorph (I := J3) g).symm.surjective.range_eq, ← Set.image_univ]
    exact isPreconnected_univ.image _
      (TauCeti.WithMetric.homeomorph (I := J3) g).symm.continuous.continuousOn⟩

private lemma finrank_R3 : Module.finrank ℝ R3 = 3 := by simp [Module.finrank_prod]

private lemma iteratedDeriv_two_eq' (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma cdInf {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) : ContDiff ℝ ∞ g :=
  hg.of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)

private lemma offAxis_cylRad_pos {p : R3} (hp : (p.1, p.2.1) ≠ (0, 0)) : 0 < cylRad p :=
  lt_of_le_of_ne (cylRad_nonneg _) fun h0 ↦ hp <| by
    have hsq := (cylRad_sq p).symm; rw [← h0, zero_pow two_ne_zero] at hsq
    exact Prod.ext (by nlinarith) (by nlinarith)

/-! ### Part 1: Global Soliton Equivalence on `CartCylManifold` -/

private lemma dense_offAxis_withMetric
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)) :
    Dense {p : TauCeti.WithMetric g | (p.ofWithMetric.1, p.ofWithMetric.2.1) ≠ (0, 0)} := by
  have hd : Dense {p : R3 | (p.1, p.2.1) ≠ (0, 0)} := Metric.dense_iff.mpr fun p ε hε ↦ by
    by_cases hxy : (p.1, p.2.1) = (0, 0)
    · refine ⟨(p.1 + ε / 2, p.2.1, p.2.2), ?_, fun h ↦ by
          have := congrArg Prod.fst h; have := congrArg Prod.fst hxy; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, add_sub_cancel_left, sub_self, abs_zero, hε, and_true]
      rw [abs_of_pos (half_pos hε)]; exact half_lt_self hε
    · exact ⟨p, Metric.mem_ball_self hε, hxy⟩
  rw [show {p : TauCeti.WithMetric g | (p.ofWithMetric.1, p.ofWithMetric.2.1) ≠ (0, 0)} =
      (TauCeti.WithMetric.homeomorph g).symm '' {p : R3 | (p.1, p.2.1) ≠ (0, 0)} from by
    ext p; simp only [Set.mem_ofPred_eq, mem_image, TauCeti.WithMetric.coe_homeomorph_symm]
    exact ⟨fun h ↦ ⟨p.ofWithMetric, h, TauCeti.WithMetric.toWithMetric_ofWithMetric g p⟩,
      fun ⟨q, hq, e⟩ ↦ by simpa [← e, TauCeti.WithMetric.ofWithMetric_toWithMetric] using hq⟩]
  exact (TauCeti.WithMetric.homeomorph g).symm.surjective.denseRange.dense_image
    (TauCeti.WithMetric.homeomorph g).symm.continuous hd

private lemma eq_cylToCart_of_offAxis {p : R3} (hp : (p.1, p.2.1) ≠ (0, 0)) :
    ∃ (t : ℝ) (_ : 0 < t) (θ : ℝ), p = cylToCart (t, θ, p.2.2) := by
  let t := cylRad p; let w : ℂ := ⟨p.1, p.2.1⟩
  have hnorm : ‖w‖ = t := by
    dsimp only [t, w]
    rw [Complex.norm_def, Complex.normSq_apply, ← Real.sqrt_sq (cylRad_nonneg _), cylRad_sq]
    simp [sq]
  refine ⟨t, offAxis_cylRad_pos hp, Complex.arg w, ?_⟩
  rw [cylToCart_apply]
  simp only [← hnorm, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]; rfl

private lemma eq_toWithMetric_cylToCart_of_offAxis
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x))
    {q : TauCeti.WithMetric g} (hq : (q.ofWithMetric.1, q.ofWithMetric.2.1) ≠ (0, 0)) :
    ∃ (t : ℝ) (_ : 0 < t) (θ : ℝ),
      q = TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, q.ofWithMetric.2.2)) := by
  obtain ⟨t, ht, θ, hp⟩ := eq_cylToCart_of_offAxis hq
  exact ⟨t, ht, θ, TauCeti.WithMetric.ofWithMetric_injective
    (by rw [TauCeti.WithMetric.ofWithMetric_toWithMetric]; exact hp)⟩

private lemma toWithMetric_cylToCart_mfderiv_isInvertible
    {g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)}
    {p : R3} (hp : p.1 ≠ 0) :
    (mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p).IsInvertible := by
  have hsc := Real.cos_sq_add_sin_sq p.2.1
  let inv : R3 →ₗ[ℝ] R3 :=
    { toFun := fun w ↦ (Real.cos p.2.1 * w.1 + Real.sin p.2.1 * w.2.1,
        (-Real.sin p.2.1 / p.1) * w.1 + (Real.cos p.2.1 / p.1) * w.2.1, w.2.2)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
  let L : R3 ≃L[ℝ] R3 := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := (fderiv ℝ cylToCart p).toLinearMap, invFun := inv
      left_inv := fun v ↦ by
        change inv (fderiv ℝ cylToCart p v) = v; rw [fderiv_cylToCart_apply]
        ext <;> simp only [inv, LinearMap.coe_mk, AddHom.coe_mk] <;>
          [linear_combination v.1 * hsc; (field_simp [hp]; linear_combination p.1 * v.2.1 * hsc)]
      right_inv := fun v ↦ by
        change fderiv ℝ cylToCart p (inv v) = v; rw [fderiv_cylToCart_apply]
        ext <;> simp only [inv, LinearMap.coe_mk, AddHom.coe_mk] <;>
          [(field_simp [hp]; linear_combination v.1 * hsc);
            (field_simp [hp]; linear_combination v.2.1 * hsc)] }
  have hcyl : (mfderiv J3 J3 cylToCart p).IsInvertible :=
    ⟨((NormedSpace.fromTangentSpace p).trans L).trans
      (NormedSpace.fromTangentSpace (cylToCart p)).symm, by ext1 v; rw [mfderiv_eq_fderiv]; rfl⟩
  rw [mfderiv_comp p (TauCeti.WithMetric.hasMFDerivAt_toWithMetric _).mdifferentiableAt
    (contMDiff_cylToCart.mdifferentiableAt (by simp))]
  exact (by rw [TauCeti.WithMetric.mfderiv_toWithMetric]; exact ⟨.refl ℝ _, rfl⟩ :
    (mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g) (cylToCart p)).IsInvertible).comp hcyl

private lemma mfderiv_ofWithMetric_toWithMetric_cylToCart
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x))
    (p : R3) (v : TangentSpace J3 p) :
    mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric
        (TauCeti.WithMetric.toWithMetric g (cylToCart p))
        (mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) p v) =
      mfderiv J3 J3 cylToCart p v := by
  have h := (TauCeti.WithMetric.hasMFDerivAt_toWithMetric (I := J3) (g := g)
    (cylToCart p)).comp p (contMDiff_cylToCart.mdifferentiableAt (by simp)).hasMFDerivAt
  rw [TauCeti.WithMetric.mfderiv_ofWithMetric_apply, h.mfderiv]; rfl

private lemma contMDiff_constTF
    (g : ContMDiffRiemannianMetric J3 ∞ R3 (fun x : R3 ↦ TangentSpace J3 x)) (w : R3) :
    ContMDiff J3 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞
      (fun q : TauCeti.WithMetric g ↦
        (⟨q, (tangentSpaceCastModel J3 q).symm w⟩ : TangentBundle J3 (TauCeti.WithMetric g))) := by
  intro q; rw [Bundle.contMDiffAt_section_iff]
  have heq : ∀ y : TauCeti.WithMetric g,
      (trivializationAt R3 (TangentSpace J3) q ⟨y, (tangentSpaceCastModel J3 y).symm w⟩).2 = w :=
    fun y ↦ by
      rw [TauCeti.WithMetric.trivializationAt_apply_snd, TangentBundle.trivializationAt_apply]
      simp [chartAt_self_eq, fderivWithin_univ]; rfl
  exact (contMDiffAt_const (c := w)).congr_of_eventuallyEq (Eventually.of_forall heq)

private lemma cartCyl_einstein_cylToCart
    {φ ψ f h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hcond : AxisMetricSmoothCond φ ψ) (h3 : AxisThreeFormSmoothCond h)
    (hpot : AxisPotentialSmoothCond f) {k : ℝ}
    (hk : ∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t)
    {t : ℝ} (ht : 0 < t) (θ z : ℝ) (u v : R3) :
    let g := cartCylMetric φ ψ hφ hψ hcond; let M := TauCeti.WithMetric g
    let H_M := cartCylThreeFormWithMetric hφ hψ hcond h hh h3
    let f_M := cartCylPotentialWithMetric hφ hψ hcond f hf hpot
    let p := TauCeti.WithMetric.toWithMetric g (cylToCart (t, θ, z))
    let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, θ, z)
    (CovariantDerivative.leviCivitaConnection J3 M).ricciTensor p (push u) (push v) +
        TauCeti.Manifold.hessian J3 f_M p (push u) (push v) -
        (1 / 2 : ℝ) * Manifold.threeFormCircProd J3 H_M p (push u) (push v) =
      (deriv (deriv f) t - (deriv (deriv φ) t / φ t + deriv (deriv ψ) t / ψ t) -
          (1 / 2 : ℝ) * k ^ 2 * Real.exp (2 * f t)) * u.1 * v.1 +
        φ t * (-(deriv (deriv φ) t + deriv φ t * deriv ψ t / ψ t) +
          deriv φ t * deriv f t - (1 / 2 : ℝ) * k ^ 2 * Real.exp (2 * f t) * φ t) *
          u.2.1 * v.2.1 +
        ψ t * (-(deriv (deriv ψ) t + deriv φ t * deriv ψ t / φ t) +
          deriv ψ t * deriv f t - (1 / 2 : ℝ) * k ^ 2 * Real.exp (2 * f t) * ψ t) *
          u.2.2 * v.2.2 := by
  intro g M H_M f_M p push
  have hric := cartCyl_ricciTensor_cylToCart hφ hψ hcond ht θ z u v
  have hhes := cartCyl_hessian_potential hφ hψ hcond hf hpot ht θ z u v
  have hcirc := cartCyl_threeFormCircProd_cylToCart hφ hψ hcond h hh h3 ht θ z (push u) (push v)
  have hu_mf := mfderiv_ofWithMetric_toWithMetric_cylToCart g (t, θ, z) u
  have hv_mf := mfderiv_ofWithMetric_toWithMetric_cylToCart g (t, θ, z) v
  have hinn : inner ℝ (push u) (push v) =
      u.1 * v.1 + (φ t) ^ 2 * u.2.1 * v.2.1 + (ψ t) ^ 2 * u.2.2 * v.2.2 := by
    rw [TauCeti.WithMetric.inner_def, TauCeti.WithMetric.ofWithMetric_toWithMetric]
    change g.inner (cylToCart (t, θ, z))
      (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (push u))
      (mfderiv J3 J3 TauCeti.WithMetric.ofWithMetric p (push v)) = _
    rw [hu_mf, hv_mf]; exact cartCylMetric_pullback_cylToCart φ ψ hφ hψ hcond (t, θ, z) u v
  have hflux : (h t / (φ t * ψ t)) ^ 2 = k ^ 2 * Real.exp (2 * f t) := by
    rw [hk t, show Real.exp (2 * f t) = Real.exp (f t) ^ 2 by rw [two_mul, Real.exp_add, sq]]
    field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']
  rw [show f_M = fun y : M ↦ cartCylPotential f hf hpot y.ofWithMetric from
    cartCylPotentialWithMetric_def hφ hψ hcond f hf hpot]
  dsimp only [p, push, H_M] at hric hhes hcirc hinn ⊢
  rw [hric, hhes, hcirc, hflux, hinn, iteratedDeriv_two_eq', iteratedDeriv_two_eq',
    iteratedDeriv_two_eq']; ring

private lemma cartCyl_dilatonFunctional_cylToCart
    {φ ψ f h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hcond : AxisMetricSmoothCond φ ψ) (h3 : AxisThreeFormSmoothCond h)
    (hpot : AxisPotentialSmoothCond f) {k : ℝ}
    (hk : ∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t) {t : ℝ} (ht : 0 < t) (θ z : ℝ) :
    Manifold.dilatonFunctional (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
        (cartCylPotentialWithMetric hφ hψ hcond f hf hpot)
        (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond)
          (cylToCart (t, θ, z))) =
      -deriv (deriv f) t - (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t +
        deriv f t ^ 2 - k ^ 2 * Real.exp (2 * f t) := by
  rw [Manifold.dilatonFunctional_def, cartCylPotentialWithMetric_def]
  have hlap := cartCyl_laplaceBeltrami_potential hφ hψ hcond hf hpot ht θ z
  have hgrad := cartCyl_norm_sq_mgradient_potential hφ hψ hcond hf hpot ht θ z
  have hnorm := cartCyl_threeFormNormSq_cylToCart hφ hψ hcond h hh h3 ht θ z
  have hflux : (h t / (φ t * ψ t)) ^ 2 = k ^ 2 * Real.exp (2 * f t) := by
    rw [hk t, show Real.exp (2 * f t) = Real.exp (f t) ^ 2 by rw [two_mul, Real.exp_add, sq]]
    field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']
  rw [hlap, hgrad, hnorm, hflux, iteratedDeriv_two_eq']; ring

/-- **Global characterization of cylindrical steady gradient generalized Ricci solitons
(`Sections 3.1–3.4`)**: on `CartCylManifold`, `(g, H, f)` is a steady gradient generalized Ricci
soliton iff `h(t) = k e^{f(t)} φ(t) ψ(t)` for some `k : ℝ` and `(φ, ψ, f, k, C)` solves
`IsReducedSolitonODE` for some dilaton constant `C : ℝ`. -/
theorem isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff
    {φ ψ f h : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h)
    (hcond : AxisMetricSmoothCond φ ψ)
    (h3 : AxisThreeFormSmoothCond h)
    (hpot : AxisPotentialSmoothCond f) :
    let o := cartCylOrientation hφ hψ hcond
    let H_M := cartCylThreeFormWithMetric hφ hψ hcond h hh h3
    let f_M := cartCylPotentialWithMetric hφ hψ hcond f hf hpot
    Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 o
        (show 2 + 1 + 0 = 3 by rfl) H_M f_M ↔
      ∃ k : ℝ, (∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t) ∧
        ∃ C : ℝ, IsReducedSolitonODE φ ψ f k C := by
  intro o H_M f_M; let g := cartCylMetric φ ψ hφ hψ hcond; let M := TauCeti.WithMetric g
  constructor
  · intro hsol
    have hmax : (SmoothForm.hodgeLaplacian o (show 3 + 0 = 3 by rfl) H_M).1 +
        TauCeti.mlieDerivForm (mgradient J3 f_M) H_M.1 = 0 :=
      congrArg (fun α : SmoothForm J3 M ℝ 3 ↦ α.1) hsol.maxwell_eq
    obtain ⟨k, hk⟩ := h_eq_exp_mul_of_maxwell hφ hψ hcond h f hh h3 hf hpot hmax
    obtain ⟨hgauge, _, _, _⟩ := maxwell_of_h_eq_exp_mul hφ hψ hcond h f hh h3 hf hpot hk
    let C := Manifold.dilatonFunctional H_M f_M (TauCeti.WithMetric.toWithMetric g (0, 0, 0))
    refine ⟨k, hk, C, fun t ht ↦ ?_⟩
    let p := TauCeti.WithMetric.toWithMetric g (cylToCart (t, 0, 0))
    let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) (t, 0, 0)
    have hE := cartCyl_einstein_cylToCart hφ hψ hf hh hcond h3 hpot hk ht 0 0
    have he₁ := (hE (1, 0, 0) (1, 0, 0)).symm.trans (hsol.einstein_eq p (push (1, 0, 0))
      (push (1, 0, 0)))
    have he₂ := (hE (0, 1, 0) (0, 1, 0)).symm.trans (hsol.einstein_eq p (push (0, 1, 0))
      (push (0, 1, 0)))
    have he₃ := (hE (0, 0, 1) (0, 0, 1)).symm.trans (hsol.einstein_eq p (push (0, 0, 1))
      (push (0, 0, 1)))
    simp only [mul_one, mul_zero, add_zero, zero_add] at he₁ he₂ he₃
    have hφp := hcond.2.2.2.2.2.1 t ht; have hψp := hcond.2.2.2.2.2.2 t
    have hphi'' : deriv (deriv φ) t = -(deriv ψ t / ψ t) * deriv φ t +
        deriv f t * deriv φ t - (1 / 2) * k ^ 2 * Real.exp (2 * f t) * φ t := by
      have h0 := (mul_eq_zero.mp he₂).resolve_left hφp.ne'; linear_combination -h0
    have hpsi'' : deriv (deriv ψ) t = -(deriv φ t / φ t) * deriv ψ t +
        deriv f t * deriv ψ t - (1 / 2) * k ^ 2 * Real.exp (2 * f t) * ψ t := by
      have h0 := (mul_eq_zero.mp he₃).resolve_left hψp.ne'; linear_combination -h0
    have hf'' : deriv (deriv f) t = (deriv φ t / φ t + deriv ψ t / ψ t) * deriv f t -
        2 * (deriv φ t * deriv ψ t) / (φ t * ψ t) - (1 / 2) * k ^ 2 * Real.exp (2 * f t) := by
      rw [hphi'', hpsi''] at he₁; field_simp [hφp.ne', hψp.ne'] at he₁ ⊢; linarith
    have hdil : Manifold.dilatonFunctional H_M f_M p = C :=
      hsol.dilaton_eq_const (Subtype.ext hgauge) p (TauCeti.WithMetric.toWithMetric g (0, 0, 0))
    rw [show H_M = cartCylThreeFormWithMetric hφ hψ hcond h hh h3 from rfl,
      show f_M = cartCylPotentialWithMetric hφ hψ hcond f hf hpot from rfl,
      cartCyl_dilatonFunctional_cylToCart hφ hψ hf hh hcond h3 hpot hk ht 0 0] at hdil
    exact ⟨hphi'', hpsi'', hf'', hdil⟩
  · rintro ⟨k, hk, C, hode⟩
    obtain ⟨_, hmax, _, _⟩ := maxwell_of_h_eq_exp_mul hφ hψ hcond h f hh h3 hf hpot hk
    refine ⟨(SmoothForm.isClosed_iff_mextDerivₗ_eq_zero H_M).mp
        (SmoothForm.isClosed_of_finrank_le (by rw [finrank_R3]) H_M),
      contMDiff_cartCylPotentialWithMetric hφ hψ hcond f hf hpot, ?_, Subtype.ext hmax⟩
    intro x u v
    let F (w₁ w₂ : R3) (q : M) : ℝ :=
      (CovariantDerivative.leviCivitaConnection J3 M).ricciTensor q
          ((tangentSpaceCastModel J3 q).symm w₁) ((tangentSpaceCastModel J3 q).symm w₂) +
        TauCeti.Manifold.hessian J3 f_M q
          ((tangentSpaceCastModel J3 q).symm w₁) ((tangentSpaceCastModel J3 q).symm w₂) -
        (1 / 2 : ℝ) * Manifold.threeFormCircProd J3 H_M q
          ((tangentSpaceCastModel J3 q).symm w₁) ((tangentSpaceCastModel J3 q).symm w₂)
    have hF_zero : ∀ w₁ w₂ : R3, ∀ q : M, F w₁ w₂ q = 0 := fun w₁ w₂ ↦ by
      have hcont : Continuous (F w₁ w₂) := continuous_iff_continuousAt.mpr fun q ↦ by
        have hc1 := contMDiff_constTF g w₁ q; have hc2 := contMDiff_constTF g w₂ q
        exact (((CovariantDerivative.leviCivitaConnection J3 M).mdifferentiableAt_ricciTensor_apply
          (hc1.mdifferentiableAt (by simp)) (hc2.mdifferentiableAt (by simp))).continuousAt.add
          (TauCeti.Manifold.contMDiffAt_hessian_pair (n := ∞) (m := ∞) (k := ∞)
            (by simp) (by simp) isOpen_univ
            ((contMDiff_cartCylPotentialWithMetric hφ hψ hcond f hf hpot).contMDiffOn.of_le
              (by simp)) (mem_univ q) hc1 hc2).continuousAt).sub
          (continuousAt_const.mul (Manifold.mdifferentiableAt_threeFormCircProd H_M
            (hc1.mdifferentiableAt (by simp)) (hc2.mdifferentiableAt (by simp))).continuousAt)
      refine fun q ↦ congrFun (hcont.ext_on (dense_offAxis_withMetric g) continuous_const
        fun q₀ hq₀ ↦ ?_) q
      obtain ⟨t, ht, θ, hq_eq⟩ := eq_toWithMetric_cylToCart_of_offAxis g hq₀; rw [hq_eq]
      let pt := (t, θ, q₀.ofWithMetric.2.2)
      let push := mfderiv J3 J3 (TauCeti.WithMetric.toWithMetric g ∘ cylToCart) pt
      obtain ⟨E_inv, hE_inv⟩ :=
        toWithMetric_cylToCart_mfderiv_isInvertible (g := g) (p := pt) ht.ne'
      let u' := E_inv.symm ((tangentSpaceCastModel J3
        (TauCeti.WithMetric.toWithMetric g (cylToCart pt))).symm w₁)
      let v' := E_inv.symm ((tangentSpaceCastModel J3
        (TauCeti.WithMetric.toWithMetric g (cylToCart pt))).symm w₂)
      have hu' : push u' = (tangentSpaceCastModel J3
          (TauCeti.WithMetric.toWithMetric g (cylToCart pt))).symm w₁ := by
        dsimp only [push, u']; rw [← hE_inv]; exact E_inv.apply_symm_apply _
      have hv' : push v' = (tangentSpaceCastModel J3
          (TauCeti.WithMetric.toWithMetric g (cylToCart pt))).symm w₂ := by
        dsimp only [push, v']; rw [← hE_inv]; exact E_inv.apply_symm_apply _
      dsimp only [F]
      rw [← hu', ← hv', cartCyl_einstein_cylToCart hφ hψ hf hh hcond h3 hpot hk ht θ
        q₀.ofWithMetric.2.2 u' v']
      rcases hode t ht with ⟨h1, h2, h3', _⟩; rw [h1, h2, h3']
      field_simp [(hcond.2.2.2.2.2.1 t ht).ne', (hcond.2.2.2.2.2.2 t).ne']; ring
    simpa only [F, ContinuousLinearEquiv.symm_apply_apply] using
      hF_zero (tangentSpaceCastModel J3 x u) (tangentSpaceCastModel J3 x v) x

/-! ### Part 2: `C^∞` Uniqueness, Explicit Global Solitons, and Classification (`Theorem 1.1`) -/

private lemma eq_explicit_and_nonneg_C_of_smooth_normalized_ode
    {k C : ℝ} {φ ψ f : ℝ → ℝ} (hk : 0 < k)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
    (hφ_pos : ∀ t > 0, 0 < φ t) (hψ_pos : ∀ t ≥ 0, 0 < ψ t)
    (hφ0 : φ 0 = 0) (hdφ0 : deriv φ 0 = 1) (hψ0 : ψ 0 = 1) (hdψ0 : deriv ψ 0 = 0)
    (hf0 : f 0 = 0) (hdf0 : deriv f 0 = 0) (hode : IsReducedSolitonODE φ ψ f k C) :
    0 ≤ C ∧ ∀ t ≥ 0,
      φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t := by
  let hnorm : IsNormalizedCylindricalReducedODE k C φ ψ f :=
    { smooth_phi := hφ
      smooth_psi := hψ
      smooth_f := hf
      phi_pos := fun ht ↦ hφ_pos _ ht
      psi_pos := fun ht ↦ hψ_pos _ ht
      phi_zero := hφ0
      deriv_phi_zero := hdφ0
      psi_zero := hψ0
      deriv_psi_zero := hdψ0
      f_zero := hf0
      deriv_f_zero := hdf0
      eq_phi_second := fun ht ↦ (hode _ ht).1
      eq_psi_second := fun ht ↦ (hode _ ht).2.1
      eq_f_second := fun ht ↦ by rw [(hode _ ht).2.2.1]; ring
      eq_dilaton := fun ht ↦ (hode _ ht).2.2.2 }
  have hC : 0 ≤ C := by
    by_contra hCneg
    exact no_global_normalized_ode_of_neg_C hk (lt_of_not_ge hCneg) hnorm
  exact ⟨hC, fun t ht ↦ eq_explicit_of_isNormalizedCylindricalReducedODE hk hC hnorm ht⟩

private lemma isReducedSolitonODE_of_normalized {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (h : IsNormalizedCylindricalReducedODE k C φ ψ f) : IsReducedSolitonODE φ ψ f k C :=
  fun _ ht ↦
    ⟨h.eq_phi_second ht, h.eq_psi_second ht, by rw [h.eq_f_second ht]; ring, h.eq_dilaton ht⟩

private lemma hodgeLaplacian_eq_of_preconnected {M : Type*} [TopologicalSpace M] [ChartedSpace R3 M]
    [IsManifold J3 ∞ M] [PreconnectedSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace J3 x)]
    [IsContMDiffRiemannianBundle J3 ∞ R3 (fun x : M ↦ TangentSpace J3 x)]
    (o₁ o₂ : TauCeti.Manifold.Orientation J3 M (Fin 3)) (H : SmoothForm J3 M ℝ 3) :
    SmoothForm.hodgeLaplacian o₁ (show 3 + 0 = 3 by rfl) H =
      SmoothForm.hodgeLaplacian o₂ (show 3 + 0 = 3 by rfl) H ∧
    SmoothForm.codifferential o₁ (show 2 + 1 + 0 = 3 by rfl) H =
      SmoothForm.codifferential o₂ (show 2 + 1 + 0 = 3 by rfl) H := by
  rcases o₁.eq_or_eq_neg o₂ with rfl | rfl <;> simp

private lemma contDiff_solitonHFun {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    ContDiff ℝ ∞
      (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t) :=
  ((contDiff_const.mul (Real.contDiff_exp.comp (cdInf (contDiff_explicitF hk hC)))).mul
    (cdInf (contDiff_explicitPhi hC k))).mul (cdInf (contDiff_explicitPsi hC k))

private lemma axisThreeFormSmoothCond_solitonHFun (k C : ℝ) :
    AxisThreeFormSmoothCond
      (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t) :=
  ⟨fun t ↦ by simp only [explicitF_neg, explicitPhi_neg, explicitPsi_neg]; ring,
    by simp [explicitPhi_at_zero]⟩

private lemma eq_explicit_all_of_nonneg {k C : ℝ} {φ ψ f : ℝ → ℝ}
    (hφ_odd : Function.Odd φ) (hψ_even : Function.Even ψ) (hf_even : Function.Even f)
    (hnn : ∀ t ≥ 0, φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t) :
    ∀ t : ℝ, φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t := fun t ↦ by
  rcases le_total 0 t with ht | ht
  · exact hnn t ht
  · obtain ⟨hφn, hψn, hfn⟩ := hnn (-t) (neg_nonneg.mpr ht)
    rw [hφ_odd t, explicitPhi_neg] at hφn; rw [hψ_even t, explicitPsi_neg] at hψn
    rw [hf_even t, explicitF_neg] at hfn; exact ⟨by linarith, hψn, hfn⟩

/-- Smooth global `3`-form `H = k e^{f(t)} φ(t) ψ(t) dt ∧ dθ ∧ dz` on `SolitonManifold hk hC`
(`Theorem 1.1` / `\label{thm:main}`). -/
def solitonThreeForm {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    SmoothForm J3 (SolitonManifold hk hC) ℝ 3 :=
  cartCylThreeFormWithMetric (cdInf (contDiff_explicitPhi hC k))
    (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC)
    (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t)
    (contDiff_solitonHFun hk hC) (axisThreeFormSmoothCond_solitonHFun k C)

theorem solitonThreeForm_def {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (hh : ContDiff ℝ ∞
      (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t))
    (h3 : AxisThreeFormSmoothCond
      (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t)) :
    solitonThreeForm hk hC =
      cartCylThreeFormWithMetric _ _ (axisMetricSmoothCond_explicit hk hC)
        (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t)
        hh h3 :=
  solitonThreeForm.eq_def hk hC

@[simp]
theorem solitonThreeForm_apply {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (p : SolitonManifold hk hC) (v : Fin 3 → TangentSpace J3 p) :
    (solitonThreeForm hk hC).1 p v =
      (cartCylThreeFormWithMetric _ _ (axisMetricSmoothCond_explicit hk hC)
        (fun t ↦ k * Real.exp (explicitF k C t) * explicitPhi k C t * explicitPsi k C t)
        ((contDiff_const.mul (Real.contDiff_exp.comp
          ((contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)))).mul
          ((contDiff_explicitPhi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)) |>.mul
          ((contDiff_explicitPsi hC k).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤)))
        ⟨fun t ↦ by simp only [explicitF_neg, explicitPhi_neg, explicitPsi_neg]; ring,
          by simp [explicitPhi_at_zero]⟩).1 p v :=
  congrArg (fun α : SmoothForm J3 (SolitonManifold hk hC) ℝ 3 ↦ α.1 p v)
    (solitonThreeForm.eq_def hk hC)

/-- Smooth global radial dilaton potential `f` on `SolitonManifold hk hC`
(`Theorem 1.1` / `\label{thm:main}`). -/
def solitonPotential {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) : SolitonManifold hk hC → ℝ :=
  cartCylPotentialWithMetric (cdInf (contDiff_explicitPhi hC k))
    (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) (explicitF k C)
    (cdInf (contDiff_explicitF hk hC)) (axisPotentialSmoothCond_explicit hk hC)

theorem solitonPotential_def {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    solitonPotential hk hC =
      cartCylPotentialWithMetric _ _ (axisMetricSmoothCond_explicit hk hC) (explicitF k C)
        ((contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤))
        (axisPotentialSmoothCond_explicit hk hC) :=
  solitonPotential.eq_def hk hC

@[simp]
theorem solitonPotential_apply {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (p : SolitonManifold hk hC) :
    solitonPotential hk hC p =
      cartCylPotentialWithMetric _ _ (axisMetricSmoothCond_explicit hk hC) (explicitF k C)
        ((contDiff_explicitF hk hC).of_le (le_top : (∞ : ℕ∞ω) ≤ ⊤))
        (axisPotentialSmoothCond_explicit hk hC) p :=
  congrFun (solitonPotential.eq_def hk hC) p

theorem solitonPotential_cylToCart {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (t θ z : ℝ) :
    solitonPotential hk hC
        (TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (t, θ, z))) =
      explicitF k C t := by
  rw [solitonPotential_def]
  exact cartCylPotentialWithMetric_cylToCart _ _ (axisMetricSmoothCond_explicit hk hC)
    (explicitF k C) _ (axisPotentialSmoothCond_explicit hk hC) t θ z

/-- **Global soliton property (`Theorem 1.1`)**: `(SolitonManifold hk hC, solitonThreeForm hk hC,
solitonPotential hk hC)` is a global smooth steady gradient generalized Ricci soliton on `ℝ³`. -/
theorem isSteadyGradientGeneralizedRicciSoliton_soliton {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 (solitonOrientation hk hC)
      (show 2 + 1 + 0 = 3 by rfl) (solitonThreeForm hk hC) (solitonPotential hk hC) := by
  let o' : TauCeti.Manifold.Orientation J3 (SolitonManifold hk hC) (Fin 3) :=
    cartCylOrientation (cdInf (contDiff_explicitPhi hC k)) (cdInf (contDiff_explicitPsi hC k))
      (axisMetricSmoothCond_explicit hk hC)
  let H' : SmoothForm J3 (SolitonManifold hk hC) ℝ 3 :=
    cartCylThreeFormWithMetric (cdInf (contDiff_explicitPhi hC k))
      (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) _
      (contDiff_solitonHFun hk hC) (axisThreeFormSmoothCond_solitonHFun k C)
  let f' : SolitonManifold hk hC → ℝ :=
    cartCylPotentialWithMetric (cdInf (contDiff_explicitPhi hC k))
      (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) (explicitF k C)
      (cdInf (contDiff_explicitF hk hC)) (axisPotentialSmoothCond_explicit hk hC)
  have hbase : Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 o'
      (show 2 + 1 + 0 = 3 by rfl) H' f' :=
    (isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff
      (cdInf (contDiff_explicitPhi hC k)) (cdInf (contDiff_explicitPsi hC k))
      (cdInf (contDiff_explicitF hk hC)) (contDiff_solitonHFun hk hC)
      (axisMetricSmoothCond_explicit hk hC) (axisThreeFormSmoothCond_solitonHFun k C)
      (axisPotentialSmoothCond_explicit hk hC)).mpr
      ⟨k, fun _ ↦ rfl, C,
        isReducedSolitonODE_of_normalized (isNormalizedCylindricalReducedODE_explicit hk hC)⟩
  have h1 : solitonThreeForm hk hC = H' :=
    solitonThreeForm_def hk hC (contDiff_solitonHFun hk hC)
      (axisThreeFormSmoothCond_solitonHFun k C)
  have h2 : solitonPotential hk hC = f' := solitonPotential_def hk hC
  rw [← h1, ← h2] at hbase
  refine ⟨hbase.isClosed, hbase.contMDiff, hbase.einstein_eq, ?_⟩
  rw [(hodgeLaplacian_eq_of_preconnected (solitonOrientation hk hC) o' (solitonThreeForm hk hC)).1]
  exact hbase.maxwell_eq

/-- **Global dilaton constant (`Theorem 1.1`, `Proposition 4.3`)**: the dilaton functional
`-Δf + |∇f|² - |H|²` of `SolitonManifold hk hC` equals `C` everywhere on `ℝ³`. -/
theorem dilatonFunctional_soliton_eq {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C)
    (q : SolitonManifold hk hC) :
    Manifold.dilatonFunctional (solitonThreeForm hk hC) (solitonPotential hk hC) q = C := by
  have hsol := isSteadyGradientGeneralizedRicciSoliton_soliton hk hC
  let o' : TauCeti.Manifold.Orientation J3 (SolitonManifold hk hC) (Fin 3) :=
    cartCylOrientation (cdInf (contDiff_explicitPhi hC k)) (cdInf (contDiff_explicitPsi hC k))
      (axisMetricSmoothCond_explicit hk hC)
  let H' : SmoothForm J3 (SolitonManifold hk hC) ℝ 3 :=
    cartCylThreeFormWithMetric (cdInf (contDiff_explicitPhi hC k))
      (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) _
      (contDiff_solitonHFun hk hC) (axisThreeFormSmoothCond_solitonHFun k C)
  let f' : SolitonManifold hk hC → ℝ :=
    cartCylPotentialWithMetric (cdInf (contDiff_explicitPhi hC k))
      (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) (explicitF k C)
      (cdInf (contDiff_explicitF hk hC)) (axisPotentialSmoothCond_explicit hk hC)
  have h1 : solitonThreeForm hk hC = H' :=
    solitonThreeForm_def hk hC (contDiff_solitonHFun hk hC)
      (axisThreeFormSmoothCond_solitonHFun k C)
  have h2 : solitonPotential hk hC = f' := solitonPotential_def hk hC
  obtain ⟨hgauge, _, _, _⟩ := maxwell_of_h_eq_exp_mul (cdInf (contDiff_explicitPhi hC k))
    (cdInf (contDiff_explicitPsi hC k)) (axisMetricSmoothCond_explicit hk hC) _ (explicitF k C)
    (contDiff_solitonHFun hk hC) (axisThreeFormSmoothCond_solitonHFun k C)
    (cdInf (contDiff_explicitF hk hC)) (axisPotentialSmoothCond_explicit hk hC) (fun _ ↦ rfl)
  change (SmoothForm.codifferential o' (show 2 + 1 + 0 = 3 by rfl) H').1 +
      TauCeti.RoughForm.interior (mgradient J3 f') H'.1 = 0 at hgauge
  rw [← h1, ← h2] at hgauge
  have hcod : SmoothForm.codifferential (solitonOrientation hk hC) (show 2 + 1 + 0 = 3 by rfl)
        (solitonThreeForm hk hC) =
      SmoothForm.codifferential o' (show 2 + 1 + 0 = 3 by rfl) (solitonThreeForm hk hC) :=
    (hodgeLaplacian_eq_of_preconnected (solitonOrientation hk hC) o' (solitonThreeForm hk hC)).2
  have hgauge' : SmoothForm.codifferential (solitonOrientation hk hC) (show 2 + 1 + 0 = 3 by rfl)
        (solitonThreeForm hk hC) +
      ⟨TauCeti.RoughForm.interior (mgradient J3 (solitonPotential hk hC))
          (solitonThreeForm hk hC).1,
        ((solitonThreeForm hk hC).isSmoothForm.interior (by
          let _ : IsManifold J3 ((∞ : ℕ∞ω) + 1) (SolitonManifold hk hC) := by
            simpa using (inferInstance : IsManifold J3 (∞ : ℕ∞ω) (SolitonManifold hk hC))
          exact contMDiff_mgradient (n := (∞ : ℕ∞ω))
            hsol.contMDiff)).mem_smoothBundleForms⟩ = 0 := by
    apply Subtype.ext
    rw [hcod, SmoothForm.add_toRoughForm, ZeroMemClass.coe_zero]
    exact hgauge
  let p₁ := TauCeti.WithMetric.toWithMetric (solitonCartMetric hk hC) (cylToCart (1, 0, 0))
  have h_eq := (cartCyl_dilatonFunctional_cylToCart (cdInf (contDiff_explicitPhi hC k))
    (cdInf (contDiff_explicitPsi hC k)) (cdInf (contDiff_explicitF hk hC))
    (contDiff_solitonHFun hk hC) (axisMetricSmoothCond_explicit hk hC)
    (axisThreeFormSmoothCond_solitonHFun k C) (axisPotentialSmoothCond_explicit hk hC)
    (fun _ ↦ rfl) one_pos 0 0).trans ((isNormalizedCylindricalReducedODE_explicit hk hC).eq_dilaton
      one_pos)
  refine (hsol.dilaton_eq_const hgauge' q p₁).trans ?_
  change Manifold.dilatonFunctional H' f' p₁ = C at h_eq
  rw [h1, h2]
  exact h_eq

/-- **Global classification of diagonal cylindrical solitons (`Theorem 1.1`)**: any smooth
diagonal cylindrical soliton `(φ, ψ, f, h)` on `CartCylManifold` with `∃ t, h t ≠ 0` has
`C_hat = (ψ 0)² C ≥ 0`, `k_hat = |k| ψ 0 e^{f 0} > 0`, and agrees everywhere on `ℝ` (after
homothety + potential shift) with `(explicitPhi, explicitPsi, explicitF)`. -/
theorem classification_diagonal_cylindrical_soliton
    {φ ψ f h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hcond : AxisMetricSmoothCond φ ψ)
    (h3 : AxisThreeFormSmoothCond h) (hpot : AxisPotentialSmoothCond f) (hne : ∃ t, h t ≠ 0)
    (hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 (cartCylOrientation hφ hψ hcond)
      (show 2 + 1 + 0 = 3 by rfl) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
      (cartCylPotentialWithMetric hφ hψ hcond f hf hpot)) :
    ∃ (k C k_hat C_hat : ℝ), 0 < k_hat ∧ 0 ≤ C_hat ∧
      (∀ t : ℝ, h t = k * Real.exp (f t) * φ t * ψ t) ∧ IsReducedSolitonODE φ ψ f k C ∧
      k_hat = |k| * ψ 0 * Real.exp (f 0) ∧ C_hat = (ψ 0) ^ 2 * C ∧
      (∀ t : ℝ, (ψ 0)⁻¹ * φ (ψ 0 * t) = explicitPhi k_hat C_hat t) ∧
      (∀ t : ℝ, (ψ 0)⁻¹ * ψ (ψ 0 * t) = explicitPsi k_hat C_hat t) ∧
      (∀ t : ℝ, f (ψ 0 * t) - f 0 = explicitF k_hat C_hat t) := by
  obtain ⟨k, hk_eq, C, hode⟩ :=
    (isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff hφ hψ hf hh hcond h3 hpot).mp hsol
  have hk_ne : k ≠ 0 := fun hk0 ↦ by rcases hne with ⟨t, ht⟩; apply ht; rw [hk_eq t, hk0]; ring
  have hψ0 : 0 < ψ 0 := hcond.2.2.2.2.1
  let lam := (ψ 0)⁻¹; have hlam : 0 < lam := inv_pos.mpr hψ0
  let a := -(f 0 + Real.log (ψ 0)); let sgn : ℝ := if 0 < k then 1 else -1
  let φ_hat : ℝ → ℝ := fun t ↦ lam * φ (t / lam)
  let ψ_hat : ℝ → ℝ := fun t ↦ lam * ψ (t / lam)
  let f_hat : ℝ → ℝ := fun t ↦ (f (t / lam) - Real.log lam) + a
  let k_hat : ℝ := sgn * (k * Real.exp (-a)); let C_hat : ℝ := lam ^ (-2 : ℤ) * C
  have hφ_hat : ContDiff ℝ ∞ φ_hat := contDiff_const.mul (hφ.comp (contDiff_id.div_const lam))
  have hψ_hat : ContDiff ℝ ∞ ψ_hat := contDiff_const.mul (hψ.comp (contDiff_id.div_const lam))
  have hf_hat : ContDiff ℝ ∞ f_hat :=
    ((hf.comp (contDiff_id.div_const lam)).sub contDiff_const).add contDiff_const
  have hode2 := (hode.homothetyRescale hφ hψ hf hlam).potentialShift a
  have hode3 : IsReducedSolitonODE φ_hat ψ_hat f_hat k_hat C_hat := by
    dsimp only [k_hat, sgn]; split_ifs
    · simpa [φ_hat, ψ_hat, f_hat, C_hat] using hode2
    · simpa [φ_hat, ψ_hat, f_hat, C_hat] using hode2.orientationReverse
  have hdφ_hat0 : deriv φ_hat 0 = 1 := by
    have h1 : HasDerivAt φ_hat (lam * (deriv φ (0 / lam) * (1 / lam))) 0 :=
      (((hφ.differentiable (by simp)) (0 / lam)).hasDerivAt.comp 0
        ((hasDerivAt_id 0).div_const lam)).const_mul lam
    rw [h1.deriv]; simp [lam, hcond.2.2.2.1, inv_mul_cancel₀ hψ0.ne']
  have hdψ_hat0 : deriv ψ_hat 0 = 0 := by
    have h1 : HasDerivAt ψ_hat (lam * (deriv ψ (0 / lam) * (1 / lam))) 0 :=
      (((hψ.differentiable (by simp)) (0 / lam)).hasDerivAt.comp 0
        ((hasDerivAt_id 0).div_const lam)).const_mul lam
    rw [h1.deriv]; simp [(axisPotentialSmoothCond_of_even hψ hcond.2.1).2]
  have hdf_hat0 : deriv f_hat 0 = 0 := by
    have h1 : HasDerivAt f_hat (deriv f (0 / lam) * (1 / lam)) 0 :=
      ((((hf.differentiable (by simp)) (0 / lam)).hasDerivAt.comp 0
        ((hasDerivAt_id 0).div_const lam)).sub_const (Real.log lam)).add_const a
    rw [h1.deriv]; simp [hpot.2]
  have hk_hat_eq : k_hat = |k| * ψ 0 * Real.exp (f 0) := by
    have hexp_a : Real.exp (-a) = ψ 0 * Real.exp (f 0) := by
      dsimp only [a]; rw [neg_neg, add_comm, Real.exp_add, Real.exp_log hψ0]
    dsimp only [k_hat, sgn]; rw [hexp_a]; split_ifs with hkp
    · rw [abs_of_pos hkp]; ring
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hkp) hk_ne)]; ring
  have hk_hat_pos : 0 < k_hat :=
    hk_hat_eq ▸ mul_pos (mul_pos (abs_pos.mpr hk_ne) hψ0) (Real.exp_pos _)
  have hC_hat_eq : C_hat = (ψ 0) ^ 2 * C := by
    dsimp only [C_hat, lam]; rw [zpow_neg, zpow_ofNat, inv_pow, inv_inv]
  obtain ⟨hC_hat_nn, heq_nn⟩ := eq_explicit_and_nonneg_C_of_smooth_normalized_ode hk_hat_pos
    hφ_hat hψ_hat hf_hat
    (fun t ht ↦ mul_pos hlam (hcond.2.2.2.2.2.1 (t / lam) (div_pos ht hlam)))
    (fun t _ ↦ mul_pos hlam (hcond.2.2.2.2.2.2 (t / lam)))
    (by simp [φ_hat, hcond.2.2.1]) hdφ_hat0 (by simp [ψ_hat, lam, inv_mul_cancel₀ hψ0.ne'])
    hdψ_hat0 (by simp [f_hat, lam, a, Real.log_inv]) hdf_hat0 hode3
  have heq_all := eq_explicit_all_of_nonneg
    (fun t ↦ by dsimp only [φ_hat]; rw [neg_div, hcond.1 (t / lam)]; ring)
    (fun t ↦ by dsimp only [ψ_hat]; rw [neg_div, hcond.2.1])
    (fun t ↦ by dsimp only [f_hat]; rw [neg_div, hpot.1]) heq_nn
  have hdiv_lam : ∀ t : ℝ, t / lam = ψ 0 * t := fun t ↦ by
    dsimp only [lam]; rw [div_inv_eq_mul, mul_comm]
  refine ⟨k, C, k_hat, C_hat, hk_hat_pos, hC_hat_nn, hk_eq, hode, hk_hat_eq, hC_hat_eq,
    fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [φ_hat, lam, hdiv_lam] using (heq_all t).1
  · simpa [ψ_hat, lam, hdiv_lam] using (heq_all t).2.1
  · simpa [f_hat, lam, a, Real.log_inv, hdiv_lam, sub_eq_add_neg, add_assoc] using (heq_all t).2.2

/-- **Constant-dilaton remark (`Section 4.1`, after `prop:explicitphipsift`)**: there are no
nontrivial diagonal cylindrical steady gradient generalized Ricci solitons with constant potential
`f`: if `f` is constant, then `h = 0` everywhere and `cartCylThreeFormWithMetric ... = 0`. -/
theorem h_eq_zero_of_const_potential
    {φ ψ f h : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hcond : AxisMetricSmoothCond φ ψ)
    (h3 : AxisThreeFormSmoothCond h) (hpot : AxisPotentialSmoothCond f)
    (hconst : ∀ t : ℝ, f t = f 0)
    (hsol : Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 (cartCylOrientation hφ hψ hcond)
      (show 2 + 1 + 0 = 3 by rfl) (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
      (cartCylPotentialWithMetric hφ hψ hcond f hf hpot)) :
    (∀ t : ℝ, h t = 0) ∧ cartCylThreeFormWithMetric hφ hψ hcond h hh h3 = 0 := by
  have hh0 : ∀ t : ℝ, h t = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨_, _, k_hat, C_hat, hk_hat, hC_hat, _, _, _, _, _, _, hf_eq⟩ :=
      classification_diagonal_cylindrical_soliton hφ hψ hf hh hcond h3 hpot hne hsol
    have hFconst : ∀ {t : ℝ}, 0 ≤ t → explicitF k_hat C_hat t = explicitF k_hat C_hat 0 :=
      fun {t} _ ↦ by rw [← hf_eq t, ← hf_eq 0, hconst (ψ 0 * t), hconst (ψ 0 * 0)]
    exact hk_hat.ne' (eq_zero_of_explicitF_const hk_hat.le hC_hat hFconst).1
  refine ⟨hh0, ?_⟩
  obtain ⟨u, hu_smooth, hvol, hcyl⟩ := cartCyl_threeForm_eq_smul_vol hφ hψ hcond h hh h3
  have hu0 : u = fun _ ↦ 0 := hu_smooth.continuous.ext_on
    (dense_offAxis_withMetric (cartCylMetric φ ψ hφ hψ hcond)) continuous_const fun q hq ↦ by
      obtain ⟨t, ht, θ, hq_eq⟩ := eq_toWithMetric_cylToCart_of_offAxis _ hq
      rw [hq_eq, hcyl ht θ q.ofWithMetric.2.2, hh0 t, zero_div]
  ext p v
  rw [ZeroMemClass.coe_zero, hvol p, hu0, zero_smul]
  rfl

/-- **Global Theorem 1.1**: existence, global smoothness, properness, metric
and geodesic completeness, global uniqueness on `ℝ`, and `C → 0⁺` convergence. -/
theorem theorem_main_global {k C : ℝ} (hk : 0 < k) (hC : 0 ≤ C) :
    let : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
    Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 (solitonOrientation hk hC)
        (show 2 + 1 + 0 = 3 by rfl) (solitonThreeForm hk hC) (solitonPotential hk hC) ∧
      (∀ q : SolitonManifold hk hC,
        Manifold.dilatonFunctional (solitonThreeForm hk hC) (solitonPotential hk hC) q = C) ∧
      ProperSpace (SolitonManifold hk hC) ∧ CompleteSpace (SolitonManifold hk hC) ∧
      (∀ q : SolitonManifold hk hC,
        TauCeti.Manifold.IsGeodesicallyCompleteAt J3 (SolitonManifold hk hC) q) ∧
      (∀ {φ ψ f : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (hf : ContDiff ℝ ∞ f)
        (hcond : AxisMetricSmoothCond φ ψ) (hpot : AxisPotentialSmoothCond f),
        ψ 0 = 1 → f 0 = 0 →
        let h : ℝ → ℝ := fun t ↦ k * Real.exp (f t) * φ t * ψ t
        ∀ (hh : ContDiff ℝ ∞ h) (h3 : AxisThreeFormSmoothCond h),
          Manifold.IsSteadyGradientGeneralizedRicciSoliton J3 (cartCylOrientation hφ hψ hcond)
            (show 2 + 1 + 0 = 3 by rfl)
            (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
            (cartCylPotentialWithMetric hφ hψ hcond f hf hpot) →
          Manifold.dilatonFunctional (cartCylThreeFormWithMetric hφ hψ hcond h hh h3)
            (cartCylPotentialWithMetric hφ hψ hcond f hf hpot)
            (TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (0, 0, 0)) = C →
          ∀ t : ℝ, φ t = explicitPhi k C t ∧ ψ t = explicitPsi k C t ∧ f t = explicitF k C t) ∧
      (∀ t : ℝ, Tendsto (fun C' ↦ (explicitPhi k C' t, explicitPsi k C' t, explicitF k C' t))
        (𝓝[>] 0) (𝓝 (phiZero k t, psiZero k t, fZero k t))) := by
  dsimp only; let _ : MetricSpace (SolitonManifold hk hC) := solitonMetricSpace hk hC
  refine ⟨isSteadyGradientGeneralizedRicciSoliton_soliton hk hC, dilatonFunctional_soliton_eq hk hC,
    properSpace_soliton hk hC, completeSpace_soliton hk hC, isGeodesicallyCompleteAt_soliton hk hC,
    ?_, fun t ↦ tendsto_explicit_nhdsGT_zero hk t⟩
  intro φ ψ f hφ hψ hf hcond hpot hψ0 hf0 hh h3 hsol hdil0
  let h : ℝ → ℝ := fun t ↦ k * Real.exp (f t) * φ t * ψ t
  obtain ⟨k', hk', C', hode⟩ :=
    (isSteadyGradientGeneralizedRicciSoliton_cartCyl_iff hφ hψ hf hh hcond h3 hpot).mp hsol
  have hne1 : Real.exp (f 1) * φ 1 * ψ 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Real.exp_pos _).ne' (hcond.2.2.2.2.2.1 1 one_pos).ne')
      (hcond.2.2.2.2.2.2 1).ne'
  have hk_eq : k' = k := mul_right_cancel₀ hne1 (by linear_combination (hk' 1).symm)
  subst hk_eq
  obtain ⟨hgauge, _, _, _⟩ := maxwell_of_h_eq_exp_mul hφ hψ hcond h f hh h3 hf hpot hk'
  let p₀ := TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (0, 0, 0)
  let p₁ := TauCeti.WithMetric.toWithMetric (cartCylMetric φ ψ hφ hψ hcond) (cylToCart (1, 0, 0))
  have hdil1 := (hsol.dilaton_eq_const (Subtype.ext hgauge) p₁ p₀).trans hdil0
  rw [cartCyl_dilatonFunctional_cylToCart hφ hψ hf hh hcond h3 hpot hk' one_pos 0 0] at hdil1
  have hC_eq : C' = C := by linarith [(hode 1 one_pos).2.2.2]
  subst hC_eq
  obtain ⟨_, heq_nn⟩ := eq_explicit_and_nonneg_C_of_smooth_normalized_ode hk hφ hψ hf
    hcond.2.2.2.2.2.1 (fun t _ ↦ hcond.2.2.2.2.2.2 t) hcond.2.2.1 hcond.2.2.2.1 hψ0
    (axisPotentialSmoothCond_of_even hψ hcond.2.1).2 hf0 hpot.2 hode
  exact eq_explicit_all_of_nonneg hcond.1 hcond.2.1 hpot.1 heq_nn

end Papers.arxiv_2606_03983
