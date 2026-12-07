module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor B. Furtat, "Convex Density Design for
   Regional Phase-Volume Contraction of Nonlinear Systems", arXiv:2610.06066,
   https://arxiv.org/abs/2610.06066. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Geometry.Manifold.Riemannian.Conformal
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Definitions and Basic Identities for Convex Density Design

Canonical definitions and basic calculus identities for parameterized log-affine reference
densities on Riemannian manifolds, covering the continuous-time setup, convex design
objectives, active sets, minimax dual quantities, scalar power-density bounds, discrete-time
weighted Jacobians, distance-weighted moments near invariant sets, and conformal metric
rescalings.

## Main declarations

* `Papers.arxiv_2610_06066.density`: log-affine reference density
  `ρ_θ(x) = exp ⟪θ, ψ(x)⟫`.
* `Papers.arxiv_2610_06066.weightedMeasure` and `Papers.arxiv_2610_06066.weightedVolume`:
  density-weighted Riemannian volume measure and set volume.
* `Papers.arxiv_2610_06066.densityDiv`: density divergence
  `D_θ f(x) = div_g f(x) + ⟪θ, L_f ψ(x)⟫`.
* `Papers.arxiv_2610_06066.contractionMargin`, `Papers.arxiv_2610_06066.admissibleSet`,
  `Papers.arxiv_2610_06066.optimalMargin`, `Papers.arxiv_2610_06066.conditioningRestrictedSet`,
  `Papers.arxiv_2610_06066.activeSet`, `Papers.arxiv_2610_06066.momentConvexHull`,
  `Papers.arxiv_2610_06066.supportFun`: convex density-design objects.
* `Papers.arxiv_2610_06066.lowerPowerBound`, `Papers.arxiv_2610_06066.upperPowerBound`,
  `Papers.arxiv_2610_06066.feasiblePowerSet`: scalar power-family interval bounds.
* `Papers.arxiv_2610_06066.discreteJacobian`,
  `Papers.arxiv_2610_06066.weightedDiscreteJacobian`,
  `Papers.arxiv_2610_06066.logWeightedJacobian`,
  `Papers.arxiv_2610_06066.discreteContractionMargin`: discrete-time map quantities.
* `Papers.arxiv_2610_06066.sqDistToSet`, `Papers.arxiv_2610_06066.distanceMoment`:
  squared distance and distance-weighted moment near an invariant set.
* `Papers.arxiv_2610_06066.conformalMetric`: conformal Riemannian metric `ρ_θ^(2/n) g`.

## Source correspondence

* `SCL_density_design_SCL_ready_v2_arxiv.tex` (`arXiv:2610.06066v1`):
  - Section 2: Eqs. (1)–(3), Proposition 1, Remark 1.
  - Section 3: Eqs. (4)–(19), Theorem 1, Propositions 2–4, Corollary 1.
  - Section 4: Jordan measurability definition (line 455).
  - Section 5: Eqs. (23)–(26), Theorem 3.
  - Section 6: Section 6 setup (`δ_N`, `M_{N,θ}`).
  - Section 7: conformal metric definition (line 595).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2610_06066

section DensitySetup

variable {M : Type*} {p : ℕ}

/-- Parameterized log-affine reference density `ρ_θ(x) = exp ⟪θ, ψ(x)⟫`. -/
@[expose]
def density (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) : ℝ :=
  Real.exp (inner ℝ θ (ψ x))

theorem density_def (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    density ψ θ x = Real.exp (inner ℝ θ (ψ x)) := rfl

/-- The log-affine density is strictly positive everywhere. -/
theorem density_pos (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    0 < density ψ θ x :=
  Real.exp_pos _

/-- The log-affine density is nonzero everywhere. -/
theorem density_ne_zero (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    density ψ θ x ≠ 0 :=
  (density_pos ψ θ x).ne'

@[simp]
theorem log_density (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    Real.log (density ψ θ x) = inner ℝ θ (ψ x) :=
  Real.log_exp _

/-- For `p = 1`, `ψ = log w`, and `θ = α`, the density reduces to the power weight `w(x) ^ α`. -/
theorem powerDensity_eq {w : M → ℝ} {x : M} (hw : 0 < w x) (α : ℝ) :
    density (p := 1) (fun y ↦ EuclideanSpace.single 0 (Real.log (w y)))
      (EuclideanSpace.single 0 α) x = w x ^ α := by
  simp only [density_def, EuclideanSpace.inner_single_left, EuclideanSpace.single,
    PiLp.single_apply, ite_true, RCLike.conj_to_real]
  rw [Real.rpow_def_of_pos hw, mul_comm]

end DensitySetup

section RiemannianDivergence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Density-weighted Riemannian measure `μ_θ = ρ_θ dV_g`. -/
@[expose]
def weightedMeasure [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) : Measure M :=
  (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (density ψ θ x))

theorem weightedMeasure_def [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) :
    weightedMeasure (I := I) ψ θ =
      (TauCeti.riemannianVolume I M).withDensity (fun x ↦ ENNReal.ofReal (density ψ θ x)) := rfl

/-- Density-weighted volume `μ_θ(D) = ∫ x in D, ρ_θ(x) dV_g(x)` of a subset `D ⊆ M`. -/
@[expose]
def weightedVolume [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (D : Set M) : ℝ :=
  ∫ x in D, density ψ θ x ∂TauCeti.riemannianVolume I M

theorem weightedVolume_def [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (D : Set M) :
    weightedVolume (I := I) ψ θ D = ∫ x in D, density ψ θ x ∂TauCeti.riemannianVolume I M := rfl

/-- Baseline divergence `a(x) = div_g f(x)` of the vector field `f`. -/
@[expose]
def baseDiv [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : (x : M) → TangentSpace I x) (x : M) : ℝ :=
  TauCeti.Manifold.divergence I f x

theorem baseDiv_def [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (f : (x : M) → TangentSpace I x) (x : M) :
    baseDiv (I := I) f x = TauCeti.Manifold.divergence I f x := rfl

/-- Directional derivative vector `b(x) = L_f ψ(x) = dψ_x(f(x)) ∈ ℝ^p`. -/
@[expose]
def baseLie {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (x : M) : EuclideanSpace ℝ (Fin p) :=
  mvfderiv I ψ x (f x)

omit [FiniteDimensional ℝ E] in
theorem baseLie_def {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (x : M) :
    baseLie (I := I) f ψ x = mvfderiv I ψ x (f x) := rfl

/-- Density divergence `D_θ f(x) = div_g f(x) + ⟪θ, L_f ψ(x)⟫`. -/
@[expose]
def densityDiv [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (f : (x : M) → TangentSpace I x) (ψ : M → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) (x : M) : ℝ :=
  baseDiv (I := I) f x + inner ℝ θ (baseLie (I := I) f ψ x)

theorem densityDiv_def [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (f : (x : M) → TangentSpace I x) (ψ : M → EuclideanSpace ℝ (Fin p))
    (θ : EuclideanSpace ℝ (Fin p)) (x : M) :
    densityDiv (I := I) f ψ θ x = baseDiv (I := I) f x + inner ℝ θ (baseLie (I := I) f ψ x) :=
  rfl

/-- Product-rule identity `D_θ f(x) = ρ_θ(x)⁻¹ div_g(ρ_θ f)(x)` at every point where `f` and
`ψ` are differentiable. -/
theorem densityDiv_eq_inv_mul_divergence_smul [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    {f : (x : M) → TangentSpace I x} {ψ : M → EuclideanSpace ℝ (Fin p)}
    (θ : EuclideanSpace ℝ (Fin p)) {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) x)
    (hψ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) ψ x) :
    densityDiv (I := I) f ψ θ x =
      (density ψ θ x)⁻¹ *
        TauCeti.Manifold.divergence I (fun y ↦ density ψ θ y • f y) x := by
  have hlin : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ inner ℝ θ (ψ y)) x :=
    ((innerSL ℝ θ).differentiableAt.mdifferentiableAt).comp x hψ
  have hexp : MDifferentiableAt I 𝓘(ℝ) (density ψ θ) x :=
    (Real.differentiableAt_exp.mdifferentiableAt).comp x hlin
  have hdiv := TauCeti.Manifold.divergence_smul_function I (density ψ θ) f x hexp hf
  change TauCeti.Manifold.divergence I (fun y ↦ density ψ θ y • f y) x =
    density ψ θ x * TauCeti.Manifold.divergence I f x +
      mvfderiv I (density ψ θ) x (f x) at hdiv
  rw [hdiv]
  have hd_lin : mvfderiv I (fun y ↦ inner ℝ θ (ψ y)) x (f x) =
      inner ℝ θ (baseLie (I := I) f ψ x) := by
    have hcomp := HasMFDerivAt.comp x
      ((innerSL ℝ θ).hasFDerivAt.hasMFDerivAt (x := ψ x)) hψ.hasMFDerivAt
    exact congrArg (fun L ↦ L (f x)) hcomp.mfderiv
  have hd_exp : mvfderiv I (density ψ θ) x (f x) =
      density ψ θ x * inner ℝ θ (baseLie (I := I) f ψ x) := by
    have hcomp := HasMFDerivAt.comp x
      ((Real.hasDerivAt_exp (inner ℝ θ (ψ x))).hasFDerivAt.hasMFDerivAt) hlin.hasMFDerivAt
    have h1 : mvfderiv I (Real.exp ∘ fun y ↦ inner ℝ θ (ψ y)) x (f x) =
        Real.exp (inner ℝ θ (ψ x)) * mvfderiv I (fun y ↦ inner ℝ θ (ψ y)) x (f x) :=
      (congrArg (fun L ↦ L (f x)) hcomp.mfderiv).trans (by
        change ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (inner ℝ θ (ψ x)))
          (mvfderiv I (fun y ↦ inner ℝ θ (ψ y)) x (f x)) = _
        rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm])
    exact h1.trans (by rw [hd_lin]; rfl)
  rw [hd_exp, densityDiv_def, baseDiv]
  have hpos : density ψ θ x ≠ 0 := density_ne_zero ψ θ x
  field_simp [hpos]

/-- For the scalar power family `p = 1`, `ψ = log w`, `θ = α`, the density divergence equals
`div_g f + α L_f(log w) = w⁻ᵅ div_g(wᵅ f)`. -/
theorem powerDensityDiv_eq [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    {f : (x : M) → TangentSpace I x} {w : M → ℝ} {x : M}
    (hf : MDifferentiableAt I I.tangent (fun y ↦ (⟨y, f y⟩ : TangentBundle I M)) x)
    (hw : MDifferentiableAt I 𝓘(ℝ) w x) (hw_pos : ∀ y, 0 < w y) (α : ℝ) :
    let ψ : M → EuclideanSpace ℝ (Fin 1) := fun y ↦ EuclideanSpace.single 0 (Real.log (w y))
    let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 α
    densityDiv (I := I) f ψ θ x =
      TauCeti.Manifold.divergence I f x +
        α * mvfderiv I (fun y ↦ Real.log (w y)) x (f x) ∧
    densityDiv (I := I) f ψ θ x =
      (w x ^ α)⁻¹ * TauCeti.Manifold.divergence I (fun y ↦ (w y ^ α) • f y) x := by
  intro ψ θ
  have hlog : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ Real.log (w y)) x :=
    ((Real.hasDerivAt_log (hw_pos x).ne').differentiableAt.mdifferentiableAt).comp x hw
  let e₀ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have he₀_apply (a : ℝ) : e₀ a = EuclideanSpace.single (0 : Fin 1) a := by
    ext i
    fin_cases i
    simp [e₀, EuclideanSpace.single]
  have hψ_eq : ψ = (⇑e₀ ∘ fun y ↦ Real.log (w y)) := funext fun y ↦ (he₀_apply _).symm
  have hψ : MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ψ x := by
    rw [hψ_eq]
    exact (e₀.differentiableAt.mdifferentiableAt).comp x hlog
  have hlie : inner ℝ θ (baseLie (I := I) f ψ x) =
      α * mvfderiv I (fun y ↦ Real.log (w y)) x (f x) := by
    have hcomp := HasMFDerivAt.comp x
      (e₀.hasFDerivAt.hasMFDerivAt (x := Real.log (w x))) hlog.hasMFDerivAt
    have hb : baseLie (I := I) f ψ x =
        EuclideanSpace.single 0 (mvfderiv I (fun y ↦ Real.log (w y)) x (f x)) := by
      have h1 : mvfderiv I (⇑e₀ ∘ fun y ↦ Real.log (w y)) x (f x) =
          e₀ (mvfderiv I (fun y ↦ Real.log (w y)) x (f x)) :=
        congrArg (fun L ↦ L (f x)) hcomp.mfderiv
      dsimp only [baseLie]
      rw [hψ_eq, h1, he₀_apply]
    rw [hb]
    simp only [θ, EuclideanSpace.inner_single_left, EuclideanSpace.single,
      PiLp.single_apply, ite_true, RCLike.conj_to_real]
  refine ⟨?_, ?_⟩
  · rw [densityDiv_def, baseDiv, hlie]
  · rw [densityDiv_eq_inv_mul_divergence_smul (I := I) θ hf hψ]
    have hdens : density ψ θ = fun y ↦ w y ^ α :=
      funext fun y ↦ powerDensity_eq (hw_pos y) α
    rw [hdens]

end RiemannianDivergence

section ConvexDesignDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Certified uniform contraction margin `q_K(θ) = inf_{x ∈ K} (-D_θ f(x))`. -/
@[expose]
def contractionMargin {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf ((fun x ↦ -densityDiv (I := I) f ψ θ x) '' K)

theorem contractionMargin_def {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M) (θ : EuclideanSpace ℝ (Fin p)) :
    contractionMargin (I := I) f ψ K θ =
      sInf ((fun x ↦ -densityDiv (I := I) f ψ θ x) '' K) := rfl

/-- Admissible parameter set `A_K(λ) = {θ ∈ Θ | ∀ x ∈ K, D_θ f(x) ≤ -λ}` for a prescribed
contraction rate `λ`. -/
@[expose]
def admissibleSet {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (K : Set M) (lam : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {θ ∈ Θ | ∀ x ∈ K, densityDiv (I := I) f ψ θ x ≤ -lam}

/-- Optimal constrained contraction margin `q_K^* = sup_{θ ∈ Θ} q_K(θ)`. -/
@[expose]
def optimalMargin {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M)
    (Θ : Set (EuclideanSpace ℝ (Fin p))) : ℝ :=
  sSup ((contractionMargin (I := I) f ψ K) '' Θ)

/-- Oscillation `osc_K(h) = sup_{x ∈ K} h(x) - inf_{x ∈ K} h(x)` of a scalar function on `K`. -/
@[expose]
def oscillation (K : Set M) (h : M → ℝ) : ℝ :=
  sSup (h '' K) - sInf (h '' K)

omit [TopologicalSpace M] in
theorem oscillation_def (K : Set M) (h : M → ℝ) :
    oscillation K h = sSup (h '' K) - sInf (h '' K) := rfl

/-- Conditioning-restricted parameter set
`Θ_{κ_ρ} = {θ ∈ Θ | osc_K(⟪θ, ψ(·)⟫) ≤ log κ_ρ}`. -/
@[expose]
def conditioningRestrictedSet {p : ℕ} (ψ : M → EuclideanSpace ℝ (Fin p))
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (K : Set M) (kappa : ℝ) :
    Set (EuclideanSpace ℝ (Fin p)) :=
  {θ ∈ Θ | oscillation K (fun x ↦ inner ℝ θ (ψ x)) ≤ Real.log kappa}

/-- Active point set `X(θ) = {x ∈ K | -a(x) - ⟪θ, b(x)⟫ = q_K(θ)}` attaining the worst-case
margin at `θ`. -/
@[expose]
def activeSet {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M)
    (θ : EuclideanSpace ℝ (Fin p)) : Set M :=
  {x ∈ K | -baseDiv (I := I) f x - inner ℝ θ (baseLie (I := I) f ψ x) =
    contractionMargin (I := I) f ψ K θ}

/-- Convex hull `C_K = co{(a(x), b(x)) : x ∈ K} ⊂ ℝ × ℝ^p` of baseline divergence-Lie pairs. -/
@[expose]
def momentConvexHull {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M) :
    Set (ℝ × EuclideanSpace ℝ (Fin p)) :=
  convexHull ℝ ((fun x ↦ (baseDiv (I := I) f x, baseLie (I := I) f ψ x)) '' K)

/-- Support function `σ_Θ(y) = sup_{θ ∈ Θ} ⟪θ, y⟫` of a parameter set `Θ ⊂ ℝ^p`. -/
@[expose]
def supportFun {p : ℕ} (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (y : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sSup ((fun θ ↦ inner ℝ θ y) '' Θ)

/-- Extended-real lower bound `L_λ ∈ [-∞, +∞]` for feasible exponents in the scalar power
family `ρ_α = w^α`. -/
@[expose]
def lowerPowerBound (f : (x : M) → TangentSpace I x) (w : M → ℝ) (K : Set M) (lam : ℝ) : EReal :=
  sSup ((fun x ↦ (((-lam - baseDiv (I := I) f x) /
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) : ℝ) : EReal)) ''
    {x ∈ K | mvfderiv I (fun y ↦ Real.log (w y)) x (f x) < 0})

/-- Extended-real upper bound `U_λ ∈ [-∞, +∞]` for feasible exponents in the scalar power
family `ρ_α = w^α`. -/
@[expose]
def upperPowerBound (f : (x : M) → TangentSpace I x) (w : M → ℝ) (K : Set M) (lam : ℝ) : EReal :=
  sInf ((fun x ↦ (((-lam - baseDiv (I := I) f x) /
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) : ℝ) : EReal)) ''
    {x ∈ K | 0 < mvfderiv I (fun y ↦ Real.log (w y)) x (f x)})

/-- Set `I_λ` of finite exponents `α ∈ ℝ` certifying `D_α f ≤ -λ` on `K`. -/
@[expose]
def feasiblePowerSet (f : (x : M) → TangentSpace I x) (w : M → ℝ) (K : Set M)
    (lam : ℝ) : Set ℝ :=
  {α : ℝ | ∀ x ∈ K, baseDiv (I := I) f x +
    α * mvfderiv I (fun y ↦ Real.log (w y)) x (f x) ≤ -lam}

end ConvexDesignDefs

section GeometryAndDiscreteDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I M) in
/-- A compact subset `A ⊆ M` is Jordan measurable when its topological frontier has zero
Riemannian volume. -/
@[expose]
def IsJordanMeasurable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (A : Set M) : Prop :=
  IsCompact A ∧ TauCeti.riemannianVolume I M (frontier A) = 0

variable (I M) in
theorem isJordanMeasurable_iff [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [LindelofSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] (A : Set M) :
    IsJordanMeasurable I M A ↔ IsCompact A ∧ TauCeti.riemannianVolume I M (frontier A) = 0 :=
  Iff.rfl

/-- Positive Riemannian Jacobian `J_P(x) = |det dP_x|` of a map `P : M → M` with respect to the
Riemannian inner product on tangent spaces. -/
@[expose]
def discreteJacobian [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (P : M → M) (x : M) : ℝ :=
  LinearMap.normDet (mfderiv I I P x).toLinearMap

theorem discreteJacobian_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : M → M) (x : M) :
    discreteJacobian (I := I) P x = LinearMap.normDet (mfderiv I I P x).toLinearMap := rfl

theorem discreteJacobian_nonneg [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (P : M → M) (x : M) : 0 ≤ discreteJacobian (I := I) P x :=
  LinearMap.normDet_nonneg _

/-- Density-weighted discrete Jacobian `J_θ P(x) = J_P(x) ρ_θ(P(x)) / ρ_θ(x)`. -/
@[expose]
def weightedDiscreteJacobian [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (P : M → M) (x : M) : ℝ :=
  discreteJacobian (I := I) P x * (density ψ θ (P x) / density ψ θ x)

theorem weightedDiscreteJacobian_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (P : M → M) (x : M) :
    weightedDiscreteJacobian (I := I) ψ θ P x =
      discreteJacobian (I := I) P x * (density ψ θ (P x) / density ψ θ x) := rfl

/-- Log weighted discrete Jacobian `ℓ_θ(x) = log J_θ P(x)`. -/
@[expose]
def logWeightedJacobian [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (P : M → M) (x : M) : ℝ :=
  Real.log (weightedDiscreteJacobian (I := I) ψ θ P x)

theorem logWeightedJacobian_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    (P : M → M) (x : M) :
    logWeightedJacobian (I := I) ψ θ P x =
      Real.log (weightedDiscreteJacobian (I := I) ψ θ P x) := rfl

/-- Affine decomposition `ℓ_θ(x) = log J_P(x) + ⟪θ, ψ(P(x)) - ψ(x)⟫` whenever `J_P(x) > 0`. -/
theorem logWeightedJacobian_eq [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p))
    {P : M → M} {x : M} (hJ : 0 < discreteJacobian (I := I) P x) :
    logWeightedJacobian (I := I) ψ θ P x =
      Real.log (discreteJacobian (I := I) P x) + inner ℝ θ (ψ (P x) - ψ x) := by
  have hpos : 0 < density ψ θ (P x) / density ψ θ x :=
    div_pos (density_pos ψ θ (P x)) (density_pos ψ θ x)
  rw [logWeightedJacobian, weightedDiscreteJacobian,
    Real.log_mul hJ.ne' hpos.ne',
    Real.log_div (density_ne_zero ψ θ (P x)) (density_ne_zero ψ θ x),
    log_density, log_density, inner_sub_right]

/-- Discrete-time contraction margin `q_K^P(θ) = inf_{x ∈ K} (-ℓ_θ(x))`. -/
@[expose]
def discreteContractionMargin [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (P : M → M) (K : Set M)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  sInf ((fun x ↦ -logWeightedJacobian (I := I) ψ θ P x) '' K)

theorem discreteContractionMargin_def [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (P : M → M) (K : Set M)
    (θ : EuclideanSpace ℝ (Fin p)) :
    discreteContractionMargin (I := I) ψ P K θ =
      sInf ((fun x ↦ -logWeightedJacobian (I := I) ψ θ P x) '' K) := rfl

omit [TopologicalSpace M] in
/-- Squared distance `δ_N(x) = dist(x, N)^2` to a subset `N ⊆ M`. -/
@[expose]
def sqDistToSet [PseudoMetricSpace M] (N : Set M) (x : M) : ℝ :=
  Metric.infDist x N ^ 2

omit [TopologicalSpace M] in
theorem sqDistToSet_def [PseudoMetricSpace M] (N : Set M) (x : M) :
    sqDistToSet N x = Metric.infDist x N ^ 2 := rfl

omit [TopologicalSpace M] in
theorem sqDistToSet_nonneg [PseudoMetricSpace M] (N : Set M) (x : M) :
    0 ≤ sqDistToSet N x :=
  sq_nonneg _

/-- Distance-weighted moment `M_{N, θ}(D) = ∫ x in D, δ_N(x) ρ_θ(x) dV_g(x)`. -/
@[expose]
def distanceMoment [PseudoMetricSpace M] [IsManifold I 1 M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (N : Set M)
    (θ : EuclideanSpace ℝ (Fin p)) (D : Set M) : ℝ :=
  ∫ x in D, sqDistToSet N x * density ψ θ x ∂TauCeti.riemannianVolume I M

theorem distanceMoment_def [PseudoMetricSpace M] [IsManifold I 1 M] [MeasurableSpace M]
    [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (N : Set M)
    (θ : EuclideanSpace ℝ (Fin p)) (D : Set M) :
    distanceMoment (I := I) ψ N θ D =
      ∫ x in D, sqDistToSet N x * density ψ θ x ∂TauCeti.riemannianVolume I M := rfl

/-- Conformal Riemannian metric `g̃_θ = ρ_θ^(2/n) g` in dimension `n`. -/
@[expose]
def conformalMetric {n_reg : ℕ∞ω} [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n_reg E (fun x : M ↦ TangentSpace I x)) {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (n : ℕ)
    (hcont : ContMDiff I 𝓘(ℝ) n_reg fun x ↦ density ψ θ x ^ ((2 : ℝ) / (n : ℝ))) :
    ContMDiffRiemannianMetric I n_reg E (fun x : M ↦ TangentSpace I x) :=
  g.rescale (fun x ↦ density ψ θ x ^ ((2 : ℝ) / (n : ℝ))) hcont
    (fun x ↦ Real.rpow_pos_of_pos (density_pos ψ θ x) _)

omit [FiniteDimensional ℝ E] in
theorem conformalMetric_def {n_reg : ℕ∞ω} [IsManifold I 1 M]
    (g : ContMDiffRiemannianMetric I n_reg E (fun x : M ↦ TangentSpace I x)) {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) (θ : EuclideanSpace ℝ (Fin p)) (n : ℕ)
    (hcont : ContMDiff I 𝓘(ℝ) n_reg fun x ↦ density ψ θ x ^ ((2 : ℝ) / (n : ℝ))) :
    conformalMetric (I := I) g ψ θ n hcont =
      g.rescale (fun x ↦ density ψ θ x ^ ((2 : ℝ) / (n : ℝ))) hcont
        (fun x ↦ Real.rpow_pos_of_pos (density_pos ψ θ x) _) := rfl

end GeometryAndDiscreteDefs

end Papers.arxiv_2610_06066
