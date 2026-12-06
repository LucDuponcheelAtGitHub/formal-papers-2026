module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# Defocusing Cubic NLS and the Physical-Space Correlation Hierarchy

Formalizes the physical-space correlation hierarchy of Section 2 (`\label{S1E1}`–`\label{S1E6}`)
in M. Escobedo and J. J. L. Velázquez, *On the onset of correlations in Wave
Turbulence close to singularities* (`arXiv:2605.02540v1`).

Working on `Vec3 := EuclideanSpace ℝ (Fin 3)` with Lebesgue volume measure and Mathlib's
coordinate Laplacian `Δ` (`InnerProductSpace.laplacian`), this module defines:
- the defocusing cubic nonlinear Schrödinger equation `IsCubicNLSSolution`, its conjugate
  evolution, Laplacian helpers (`laplacian_conj`, `laplacian_const_mul`, `laplacian_cexp_inner`),
  and a non-constant dispersive plane-wave solution witness `planeWave_isCubicNLSSolution`;
- the `(L, M)`-point field product `prodCorr` and statistical correlation functions
  `correlationFn`, together with permutation and spatial translation invariance
  and the reduced translation-invariant `(2, 2)` correlation `reducedCorrTwo`;
- the diagonal insertion operator `diagInsert` and exact physical-space hierarchy
  PDE `SatisfiesCorrHierarchy`, proved both pathwise (`prodCorr`) and under
  expectation (`correlationFn`) via dominated differentiation and `ContDiffOn` Taylor-series
  integration under the integral sign.

## Main declarations

- `Papers.arxiv_2605_02540.Vec3`, `Papers.arxiv_2605_02540.finrank_vec3`
- `Papers.arxiv_2605_02540.laplacian_conj`, `Papers.arxiv_2605_02540.laplacian_const_mul`,
  `Papers.arxiv_2605_02540.laplacian_cexp_inner`
- `Papers.arxiv_2605_02540.IsCubicNLSSolution`,
  `Papers.arxiv_2605_02540.isCubicNLSSolution_iff`,
  `Papers.arxiv_2605_02540.IsCubicNLSSolution.conj_evol`,
  `Papers.arxiv_2605_02540.planeWave_isCubicNLSSolution`
- `Papers.arxiv_2605_02540.prodCorr`, `Papers.arxiv_2605_02540.correlationFn`,
  `Papers.arxiv_2605_02540.correlationFn_comp_perm_left`,
  `Papers.arxiv_2605_02540.correlationFn_comp_perm_right`,
  `Papers.arxiv_2605_02540.correlationFn_translate`,
  `Papers.arxiv_2605_02540.reducedCorrTwo`,
  `Papers.arxiv_2605_02540.eq_reducedCorrTwo_of_translate_inv`,
  `Papers.arxiv_2605_02540.diagInsert`
- `Papers.arxiv_2605_02540.SatisfiesCorrHierarchy`,
  `Papers.arxiv_2605_02540.satisfiesCorrHierarchy_iff`,
  `Papers.arxiv_2605_02540.prodCorr_satisfiesCorrHierarchy`,
  `Papers.arxiv_2605_02540.correlationFn_satisfiesCorrHierarchy`

## Source correspondence

- `PaperHierarchies4CC_copia_5.tex`, Section 2 (lines 264–390,
  lines 556–562, and lines 834–844):
  - `\label{S1E1}`–`\label{S1E2}`: `IsCubicNLSSolution`, `IsCubicNLSSolution.conj_evol`.
  - `\label{S1E5}`: `prodCorr`, `correlationFn`, `correlationFn_comp_perm_left`,
    `correlationFn_comp_perm_right`, `correlationFn_translate`.
  - Lines 834–844: `reducedCorrTwo`, `eq_reducedCorrTwo_of_translate_inv`.
  - `\label{FLM}`: `diagInsert`.
  - `\label{S1E6}`: `SatisfiesCorrHierarchy`, `prodCorr_satisfiesCorrHierarchy`,
    `correlationFn_satisfiesCorrHierarchy`.

## Formalization Notes

- In `\label{FLM}` / `\label{T1E1BB}` (line 593), the second sum prints `F^{\{x_j\}}_{L,M}`
  where `F^{\{y_j\}}_{L,M}` is meant (`\label{S1E6}` and `\label{T1E5}` have `y_j`).
-/

public section

namespace Papers.arxiv_2605_02540

open MeasureTheory Complex
open scoped BigOperators Laplacian InnerProductSpace

/-- Three-dimensional Euclidean space `ℝ³` with its standard `ℓ²` inner product and norm. -/
abbrev Vec3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The real vector-space dimension of `Vec3` is `3`. -/
theorem finrank_vec3 : Module.finrank ℝ Vec3 = 3 := by
  simp [Vec3]

/-! ### Spatial Laplacian helpers and the defocusing cubic NLS -/

section CubicNLS

/-- Complex conjugation commutes with the spatial Laplacian on `Vec3`. -/
theorem laplacian_conj (f : Vec3 → ℂ) (x : Vec3) :
    Δ (fun y ↦ starRingEnd ℂ (f y)) x = starRingEnd ℂ (Δ f x) :=
  congrArg (fun g : Vec3 → ℂ ↦ g x)
    (InnerProductSpace.laplacian_CLE_comp_left (l := Complex.conjCLE) (f := f))

/-- Pointwise multiplication by a complex constant commutes with the spatial Laplacian on `Vec3`. -/
theorem laplacian_const_mul (c : ℂ) (f : Vec3 → ℂ) (x : Vec3) :
    Δ (fun y ↦ c * f y) x = c * Δ f x := by
  by_cases hc : c = 0
  · subst hc
    simp
  · let e : ℂ ≃L[ℝ] ℂ :=
      { toLinearEquiv :=
          { toFun := fun z ↦ c * z
            invFun := fun z ↦ c⁻¹ * z
            map_add' := fun z w ↦ mul_add c z w
            map_smul' := fun r z ↦ by simp [Algebra.smul_def]; ring
            left_inv := fun z ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
            right_inv := fun z ↦ by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }
        continuous_toFun := continuous_const.mul continuous_id
        continuous_invFun := continuous_const.mul continuous_id }
    exact congrArg (fun g : Vec3 → ℂ ↦ g x)
      (InnerProductSpace.laplacian_CLE_comp_left (l := e) (f := f))

/-- Spatial Laplacian of a complex plane wave `y ↦ exp(i ⟪k₀, y⟫)`:
`Δ (y ↦ exp(i ⟪k₀, y⟫)) x = -|k₀|² exp(i ⟪k₀, x⟫)`. -/
theorem laplacian_cexp_inner (k₀ x : Vec3) :
    Δ (fun y : Vec3 ↦ Complex.exp (Complex.I * (inner ℝ k₀ y : ℂ))) x =
      -((‖k₀‖ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (inner ℝ k₀ x : ℂ)) := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let L : Vec3 →L[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k₀))
  have hL : ∀ y : Vec3, L y = Complex.I * (inner ℝ k₀ y : ℂ) := by
    intro y
    simp [L, smul_eq_mul]
  let f : Vec3 → ℂ := fun y ↦ Complex.exp (L y)
  have hfun : (fun y : Vec3 ↦ Complex.exp (Complex.I * (inner ℝ k₀ y : ℂ))) = f := by
    ext y
    simp [f, hL]
  have hf1 : ∀ y : Vec3, HasFDerivAt f ((f y) • L) y := by
    intro y
    have hexp := ((Complex.hasDerivAt_exp (L y)).hasFDerivAt.restrictScalars ℝ).comp y
      L.hasFDerivAt
    have heq : f y • L =
        ContinuousLinearMap.restrictScalars ℝ
          (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L y))) ∘SL L := by
      ext v
      simp [f, mul_comm]
    exact heq ▸ hexp
  have hfderiv : fderiv ℝ f = fun y ↦ (f y) • L := funext fun y ↦ (hf1 y).fderiv
  have hlap : Δ f x = ∑ d : Fin 3, iteratedFDeriv ℝ 2 f x ![b d, b d] :=
    congrArg (fun g : Vec3 → ℂ ↦ g x)
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b)
  rw [hfun, hlap]
  have hterm : ∀ d : Fin 3,
      iteratedFDeriv ℝ 2 f x ![b d, b d] = f x * (L (b d)) ^ 2 := by
    intro d
    rw [iteratedFDeriv_two_apply, hfderiv]
    have hsm : HasFDerivAt (fun z : Vec3 ↦ f z • L) (((f x) • L).smulRight L) x :=
      (hf1 x).smul_const L
    rw [hsm.fderiv]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simp_rw [hterm, hL, ← Finset.mul_sum]
  have hsq : ∑ d : Fin 3, (Complex.I * (inner ℝ k₀ (b d) : ℂ)) ^ 2 =
      -((‖k₀‖ ^ 2 : ℝ) : ℂ) := by
    have hparseval : ∑ d : Fin 3, ‖inner ℝ k₀ (b d)‖ ^ 2 = ‖k₀‖ ^ 2 := by
      have h := b.sum_sq_norm_inner_right k₀
      simpa only [real_inner_comm] using h
    have hparseval' : ∑ d : Fin 3, (inner ℝ k₀ (b d)) ^ 2 = ‖k₀‖ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using hparseval
    have hparsevalC : (∑ d : Fin 3, ((inner ℝ k₀ (b d) : ℝ) : ℂ) ^ 2) =
        ((‖k₀‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hparseval'
    calc
      ∑ d : Fin 3, (Complex.I * (inner ℝ k₀ (b d) : ℂ)) ^ 2
        = ∑ d : Fin 3, (Complex.I ^ 2) * ((inner ℝ k₀ (b d) : ℝ) : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun d _ ↦ by ring
      _ = Complex.I ^ 2 * ∑ d : Fin 3, ((inner ℝ k₀ (b d) : ℝ) : ℂ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ = -((‖k₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [hparsevalC, Complex.I_sq]
            ring
  rw [hsq]
  simp [f, hL, mul_comm]

/-- A function `u : ℝ → Vec3 → ℂ` solves the defocusing cubic nonlinear Schrödinger equation:
`i ∂_t u(x, t) = -(1/2) Δ u(x, t) + ε |u(x, t)|² u(x, t)`. -/
def IsCubicNLSSolution (ε : ℝ) (u : ℝ → Vec3 → ℂ) : Prop :=
  ∀ t x,
    DifferentiableAt ℝ (fun s ↦ u s x) t ∧
    Complex.I * deriv (fun s ↦ u s x) t =
      -(1 / 2 : ℂ) * Δ (u t) x +
        (ε : ℂ) * (starRingEnd ℂ (u t x) * u t x) * u t x

/-- Unfolding lemma for `IsCubicNLSSolution`. -/
theorem isCubicNLSSolution_iff (ε : ℝ) (u : ℝ → Vec3 → ℂ) :
    IsCubicNLSSolution ε u ↔
      ∀ t x,
        DifferentiableAt ℝ (fun s ↦ u s x) t ∧
        Complex.I * deriv (fun s ↦ u s x) t =
          -(1 / 2 : ℂ) * Δ (u t) x +
            (ε : ℂ) * (starRingEnd ℂ (u t x) * u t x) * u t x := by
  rw [IsCubicNLSSolution]

/-- Complex-conjugate evolution equation for a solution of the defocusing cubic NLS with real
coupling `ε`: `i ∂_t (u*) = (1/2) Δ (u*) - ε |u|² u*`. -/
theorem IsCubicNLSSolution.conj_evol {ε : ℝ} {u : ℝ → Vec3 → ℂ}
    (hu : IsCubicNLSSolution ε u) (t : ℝ) (x : Vec3) :
    DifferentiableAt ℝ (fun s ↦ starRingEnd ℂ (u s x)) t ∧
    Complex.I * deriv (fun s ↦ starRingEnd ℂ (u s x)) t =
      (1 / 2 : ℂ) * Δ (fun y ↦ starRingEnd ℂ (u t y)) x -
        (ε : ℂ) * (starRingEnd ℂ (u t x) * u t x) * starRingEnd ℂ (u t x) := by
  obtain ⟨hdiff, heq⟩ := hu t x
  have hstar : HasDerivAt (fun s ↦ starRingEnd ℂ (u s x))
      (starRingEnd ℂ (deriv (fun s ↦ u s x) t)) t :=
    hdiff.hasDerivAt.star
  refine ⟨hstar.differentiableAt, ?_⟩
  rw [hstar.deriv, laplacian_conj]
  have hconj := congrArg (starRingEnd ℂ) heq
  simp only [map_mul, map_add, map_neg, map_div₀, map_one, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
  have hneg := congrArg Neg.neg hconj
  simp only [neg_mul, neg_neg, neg_add] at hneg
  rw [hneg]
  ring

/-- **Dispersive plane-wave witness for `IsCubicNLSSolution`**: for any coupling `ε : ℝ`,
amplitude `A : ℂ`, and wave vector `k₀ : Vec3`, the plane wave
`u(t, x) = A * exp(i (⟪k₀, x⟫ - (|k₀|² / 2 + ε |A|²) t))` solves the defocusing cubic NLS. -/
theorem planeWave_isCubicNLSSolution (ε : ℝ) (A : ℂ) (k₀ : Vec3) :
    let ω : ℝ := ‖k₀‖ ^ 2 / 2 + ε * Complex.normSq A
    let u : ℝ → Vec3 → ℂ := fun t x ↦
      A * Complex.exp (Complex.I * ((inner ℝ k₀ x - ω * t : ℝ) : ℂ))
    IsCubicNLSSolution ε u := by
  intro ω u t x
  have hphase_deriv : HasDerivAt (fun s : ℝ ↦ Complex.I * ((inner ℝ k₀ x - ω * s : ℝ) : ℂ))
      (Complex.I * ((-ω : ℝ) : ℂ)) t := by
    have hreal : HasDerivAt (fun s : ℝ ↦ inner ℝ k₀ x - ω * s) (-ω) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ ω * s) (ω * 1) t := (hasDerivAt_id t).const_mul ω
      have h2 : HasDerivAt (fun s : ℝ ↦ inner ℝ k₀ x - ω * s) (-(ω * 1)) t :=
        h1.const_sub (inner ℝ k₀ x)
      rwa [mul_one] at h2
    exact hreal.ofReal_comp.const_mul Complex.I
  have hu_deriv : HasDerivAt (fun s ↦ u s x)
      (u t x * (Complex.I * ((-ω : ℝ) : ℂ))) t := by
    convert (hphase_deriv.cexp).const_mul A using 1
    simp only [u]
    ring
  refine ⟨hu_deriv.differentiableAt, ?_⟩
  rw [hu_deriv.deriv]
  have hsep : u t = fun y : Vec3 ↦
      (A * Complex.exp (Complex.I * ((-ω * t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * (inner ℝ k₀ y : ℂ)) := by
    ext y
    dsimp only [u]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hlap : Δ (u t) x = -((‖k₀‖ ^ 2 : ℝ) : ℂ) * u t x := by
    rw [hsep, laplacian_const_mul, laplacian_cexp_inner]
    dsimp only
    ring
  have hmod : starRingEnd ℂ (u t x) * u t x = (Complex.normSq A : ℂ) := by
    simp only [u, map_mul]
    have hexp1 : starRingEnd ℂ (Complex.exp (Complex.I * ((inner ℝ k₀ x - ω * t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((inner ℝ k₀ x - ω * t : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    calc
      (starRingEnd ℂ A * starRingEnd ℂ (Complex.exp _)) * (A * Complex.exp _)
        = (A * starRingEnd ℂ A) * (starRingEnd ℂ (Complex.exp _) * Complex.exp _) := by ring
      _ = (Complex.normSq A : ℂ) * 1 := by rw [Complex.mul_conj, hexp1]
      _ = (Complex.normSq A : ℂ) := mul_one _
  rw [hlap, hmod]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    Complex.I * (u t x * (Complex.I * ((-ω : ℝ) : ℂ)))
      = (Complex.I * Complex.I) * ((-ω : ℝ) : ℂ) * u t x := by ring
    _ = (ω : ℂ) * u t x := by rw [hI2]; push_cast; ring
    _ = -(1 / 2 : ℂ) * (-((‖k₀‖ ^ 2 : ℝ) : ℂ) * u t x) +
          (ε : ℂ) * (Complex.normSq A : ℂ) * u t x := by
        simp only [ω]
        push_cast
        ring

end CubicNLS

/-! ### Correlation functions, symmetries, and exact hierarchy PDE -/

section CorrelationHierarchy

/-- Deterministic `(L, M)`-point field product at time `t`:
`∏_{j=1}^L u*(x_j, t) · ∏_{ℓ=1}^M u(y_ℓ, t)`. -/
def prodCorr (u : ℝ → Vec3 → ℂ) (L M : ℕ) (t : ℝ)
    (x : Fin L → Vec3) (y : Fin M → Vec3) : ℂ :=
  (∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ ℓ : Fin M, u t (y ℓ))

/-- Unfolding lemma for `prodCorr`. -/
theorem prodCorr_def (u : ℝ → Vec3 → ℂ) (L M : ℕ) (t : ℝ)
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    prodCorr u L M t x y =
      (∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ ℓ : Fin M, u t (y ℓ)) := by
  rw [prodCorr]

/-- Evaluation formula for `prodCorr`. -/
@[simp, grind =]
theorem prodCorr_apply (u : ℝ → Vec3 → ℂ) (L M : ℕ) (t : ℝ)
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    prodCorr u L M t x y =
      (∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ ℓ : Fin M, u t (y ℓ)) := by
  rw [prodCorr]

/-- The `(L, M)`-point correlation function of a complex random field
`u : Vec3 → Ω → ℂ` with respect to a measure `μ`:
`F_{L,M}(x_1,…,x_L; y_1,…,y_M) = E[∏_{j=1}^L u*(x_j) · ∏_{ℓ=1}^M u(y_ℓ)]`. -/
noncomputable def correlationFn {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Vec3 → Ω → ℂ) (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) : ℂ :=
  ∫ ω, (∏ j : Fin L, starRingEnd ℂ (u (x j) ω)) * (∏ ℓ : Fin M, u (y ℓ) ω) ∂μ

/-- Unfolding lemma for `correlationFn`. -/
theorem correlationFn_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Vec3 → Ω → ℂ) (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u L M x y =
      ∫ ω, (∏ j : Fin L, starRingEnd ℂ (u (x j) ω)) * (∏ ℓ : Fin M, u (y ℓ) ω) ∂μ := by
  rw [correlationFn]

/-- Left permutation invariance of `correlationFn` under any permutation `σ ∈ S_L`. -/
@[simp]
theorem correlationFn_comp_perm_left {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Vec3 → Ω → ℂ) {L M : ℕ} (σ : Equiv.Perm (Fin L))
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u L M (x ∘ σ) y = correlationFn μ u L M x y := by
  simp only [correlationFn_def, Function.comp_apply]
  congr 1 with ω
  rw [Equiv.prod_comp σ (fun j ↦ starRingEnd ℂ (u (x j) ω))]

/-- Right permutation invariance of `correlationFn` under any permutation `τ ∈ S_M`. -/
@[simp]
theorem correlationFn_comp_perm_right {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u : Vec3 → Ω → ℂ) {L M : ℕ} (τ : Equiv.Perm (Fin M))
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u L M x (y ∘ τ) = correlationFn μ u L M x y := by
  simp only [correlationFn_def, Function.comp_apply]
  congr 1 with ω
  rw [Equiv.prod_comp τ (fun ℓ ↦ u (y ℓ) ω)]

/-- Spatial translation invariance of `correlationFn`: if spatial shift by `a` is realized by a
measure-preserving measurable equivalence `T : Ω ≃ᵐ Ω` on `(Ω, μ)`, then
`F_{L,M}(x + a; y + a) = F_{L,M}(x; y)`. -/
theorem correlationFn_translate {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : Vec3 → Ω → ℂ} {a : Vec3} {T : Ω ≃ᵐ Ω} (hT : MeasurePreserving T μ μ)
    (hshift : ∀ x ω, u (x + a) ω = u x (T ω))
    (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u L M (fun j ↦ x j + a) (fun ℓ ↦ y ℓ + a) = correlationFn μ u L M x y := by
  simp only [correlationFn_def, hshift]
  exact hT.integral_comp' (g := fun ω ↦
    (∏ j : Fin L, starRingEnd ℂ (u (x j) ω)) * (∏ ℓ : Fin M, u (y ℓ) ω))

/-- Reduced three-variable representation `F_{2,2}^{(τ)}(x_1, x_2; y_1) = F_{2,2}(x_1, x_2; y_1, 0)`
of a translation-invariant `(2, 2)` correlation function. -/
def reducedCorrTwo (F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ)
    (x₁ x₂ y₁ : Vec3) : ℂ :=
  F₂₂ ![x₁, x₂] ![y₁, 0]

/-- Unfolding lemma for `reducedCorrTwo`. -/
theorem reducedCorrTwo_def (F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ)
    (x₁ x₂ y₁ : Vec3) :
    reducedCorrTwo F₂₂ x₁ x₂ y₁ = F₂₂ ![x₁, x₂] ![y₁, 0] := by
  rw [reducedCorrTwo]

/-- For any translation-invariant `F_{2,2}`, `F_{2,2}(x_1, x_2; y_1, y_2)` equals
`F_{2,2}^{(τ)}(x_1 - y_2, x_2 - y_2; y_1 - y_2)`. -/
theorem eq_reducedCorrTwo_of_translate_inv
    {F₂₂ : (Fin 2 → Vec3) → (Fin 2 → Vec3) → ℂ}
    (htrans : ∀ (x y : Fin 2 → Vec3) (a : Vec3),
      F₂₂ (fun j ↦ x j + a) (fun ℓ ↦ y ℓ + a) = F₂₂ x y)
    (x₁ x₂ y₁ y₂ : Vec3) :
    F₂₂ ![x₁, x₂] ![y₁, y₂] = reducedCorrTwo F₂₂ (x₁ - y₂) (x₂ - y₂) (y₁ - y₂) := by
  rw [reducedCorrTwo_def, ← htrans ![x₁ - y₂, x₂ - y₂] ![y₁ - y₂, 0] y₂]
  congr 1 <;> ext i <;> fin_cases i <;> simp

/-- Diagonal insertion operator:
`F_{L,M}^{\{z\}}(x_1,…,x_L; y_1,…,y_M) = F_{L+1,M+1}(x_1,…,x_L, z; y_1,…,y_M, z)`. -/
def diagInsert {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (z : Vec3) (x : Fin L → Vec3) (y : Fin M → Vec3) : ℂ :=
  Fnext (Fin.snoc x z) (Fin.snoc y z)

/-- Unfolding lemma for `diagInsert`. -/
theorem diagInsert_def {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (z : Vec3) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    diagInsert Fnext z x y = Fnext (Fin.snoc x z) (Fin.snoc y z) := by
  rw [diagInsert]

/-- Evaluation formula for `diagInsert`. -/
@[simp, grind =]
theorem diagInsert_apply {L M : ℕ}
    (Fnext : (Fin (L + 1) → Vec3) → (Fin (M + 1) → Vec3) → ℂ)
    (z : Vec3) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    diagInsert Fnext z x y = Fnext (Fin.snoc x z) (Fin.snoc y z) := by
  rw [diagInsert]

/-- The exact physical-space correlation hierarchy PDE:
`F_{L,M}` is differentiable in `t` and satisfies
`i ∂_t F_{L,M}(x; y; t) = (1/2)(∑_j Δ_{x_j} - ∑_ℓ Δ_{y_ℓ}) F_{L,M}
  - ε ∑_j F_{L,M}^{\{x_j\}} + ε ∑_ℓ F_{L,M}^{\{y_ℓ\}}`. -/
def SatisfiesCorrHierarchy (ε : ℝ)
    (F : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ) : Prop :=
  ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3),
    DifferentiableAt ℝ (fun s ↦ F L M s x y) t ∧
    Complex.I * deriv (fun s ↦ F L M s x y) t =
      (1 / 2 : ℂ) *
        ((∑ j : Fin L, Δ (fun z ↦ F L M t (Function.update x j z) y) (x j)) -
         (∑ ℓ : Fin M, Δ (fun z ↦ F L M t x (Function.update y ℓ z)) (y ℓ))) -
      (ε : ℂ) * (∑ j : Fin L, diagInsert (F (L + 1) (M + 1) t) (x j) x y) +
      (ε : ℂ) * (∑ ℓ : Fin M, diagInsert (F (L + 1) (M + 1) t) (y ℓ) x y)

/-- Unfolding lemma for `SatisfiesCorrHierarchy`. -/
theorem satisfiesCorrHierarchy_iff (ε : ℝ)
    (F : ∀ L M : ℕ, ℝ → (Fin L → Vec3) → (Fin M → Vec3) → ℂ) :
    SatisfiesCorrHierarchy ε F ↔
      ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3),
        DifferentiableAt ℝ (fun s ↦ F L M s x y) t ∧
        Complex.I * deriv (fun s ↦ F L M s x y) t =
          (1 / 2 : ℂ) *
            ((∑ j : Fin L, Δ (fun z ↦ F L M t (Function.update x j z) y) (x j)) -
             (∑ ℓ : Fin M, Δ (fun z ↦ F L M t x (Function.update y ℓ z)) (y ℓ))) -
          (ε : ℂ) * (∑ j : Fin L, diagInsert (F (L + 1) (M + 1) t) (x j) x y) +
          (ε : ℂ) * (∑ ℓ : Fin M, diagInsert (F (L + 1) (M + 1) t) (y ℓ) x y) := by
  rw [SatisfiesCorrHierarchy]

private lemma prod_update_factor {n : ℕ} (g : Vec3 → ℂ) (x : Fin n → Vec3) (j : Fin n) (z : Vec3) :
    (∏ i : Fin n, g (Function.update x j z i)) =
      (∏ i ∈ Finset.univ.erase j, g (x i)) * g z := by
  rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g (Function.update x j z i)) (Finset.mem_univ j),
    Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

private lemma diagInsert_prodCorr (u : ℝ → Vec3 → ℂ) (L M : ℕ) (t : ℝ)
    (z : Vec3) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    diagInsert (prodCorr u (L + 1) (M + 1) t) z x y =
      (starRingEnd ℂ (u t z) * u t z) * prodCorr u L M t x y := by
  simp only [diagInsert_apply, prodCorr_def, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
  ring

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℂ) (t : ℝ) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) t) :
    HasDerivAt (fun r ↦ ∏ i ∈ s, f i r)
      (∑ i ∈ s, (∏ k ∈ s.erase i, f k t) * deriv (f i) t) t := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const t (1 : ℂ)
  | @insert a s ha ih =>
    have ha_diff : DifferentiableAt ℝ (f a) t := hf a (Finset.mem_insert_self a s)
    have hs_diff : ∀ i ∈ s, DifferentiableAt ℝ (f i) t :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod := ha_diff.hasDerivAt.mul (ih hs_diff)
    have hfun : (fun r ↦ ∏ i ∈ insert a s, f i r) =
        fun r ↦ f a r * ∏ i ∈ s, f i r := by
      ext r
      exact Finset.prod_insert ha
    rw [hfun]
    convert hprod using 1
    rw [Finset.sum_insert ha, Finset.erase_insert ha, mul_comm (deriv (f a) t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : a ≠ i := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha, hne])]
    ring

private lemma hasDerivAt_prodCorr {ε : ℝ} {u : ℝ → Vec3 → ℂ} (hu : IsCubicNLSSolution ε u)
    (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    HasDerivAt (fun s ↦ prodCorr u L M s x y)
      ((∑ j : Fin L, (∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) *
          deriv (fun s ↦ starRingEnd ℂ (u s (x j))) t) * (∏ ℓ : Fin M, u t (y ℓ)) +
       (∏ j : Fin L, starRingEnd ℂ (u t (x j))) *
        (∑ ℓ : Fin M, (∏ k ∈ Finset.univ.erase ℓ, u t (y k)) *
          deriv (fun s ↦ u s (y ℓ)) t)) t := by
  have hdiff_left : ∀ j ∈ (Finset.univ : Finset (Fin L)),
      DifferentiableAt ℝ (fun s ↦ starRingEnd ℂ (u s (x j))) t :=
    fun j _ ↦ (hu.conj_evol t (x j)).1
  have hdiff_right : ∀ ℓ ∈ (Finset.univ : Finset (Fin M)),
      DifferentiableAt ℝ (fun s ↦ u s (y ℓ)) t :=
    fun ℓ _ ↦ (hu t (y ℓ)).1
  have hL := hasDerivAt_finset_prod Finset.univ (fun j s ↦ starRingEnd ℂ (u s (x j))) t hdiff_left
  have hR := hasDerivAt_finset_prod Finset.univ (fun ℓ s ↦ u s (y ℓ)) t hdiff_right
  have hfun : (fun s ↦ prodCorr u L M s x y) =
      (fun s ↦ ∏ j : Fin L, starRingEnd ℂ (u s (x j))) * (fun s ↦ ∏ ℓ : Fin M, u s (y ℓ)) := rfl
  rw [hfun]
  exact hL.mul hR

/-- **Exact derivation of the correlation hierarchy PDE from cubic NLS**:
for any solution `u` of `IsCubicNLSSolution ε u`, the deterministic `(L, M)`-point field products
`prodCorr u` satisfy `SatisfiesCorrHierarchy ε (prodCorr u)` identically for all `L, M, t, x, y`. -/
theorem prodCorr_satisfiesCorrHierarchy {ε : ℝ} {u : ℝ → Vec3 → ℂ}
    (hu : IsCubicNLSSolution ε u) :
    SatisfiesCorrHierarchy ε (prodCorr u) := by
  intro L M t x y
  refine ⟨(hasDerivAt_prodCorr hu L M t x y).differentiableAt, ?_⟩
  rw [(hasDerivAt_prodCorr hu L M t x y).deriv]
  have hLHS : Complex.I *
      ((∑ j : Fin L, (∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) *
          deriv (fun s ↦ starRingEnd ℂ (u s (x j))) t) * (∏ ℓ : Fin M, u t (y ℓ)) +
       (∏ j : Fin L, starRingEnd ℂ (u t (x j))) *
        (∑ ℓ : Fin M, (∏ k ∈ Finset.univ.erase ℓ, u t (y k)) *
          deriv (fun s ↦ u s (y ℓ)) t)) =
      (∑ j : Fin L,
        ((∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) * (∏ ℓ : Fin M, u t (y ℓ))) *
          (Complex.I * deriv (fun s ↦ starRingEnd ℂ (u s (x j))) t)) +
      (∑ ℓ : Fin M,
        ((∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ k ∈ Finset.univ.erase ℓ, u t (y k))) *
          (Complex.I * deriv (fun s ↦ u s (y ℓ)) t)) := by
    rw [mul_add, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hLHS]
  have hLapL : ∀ j : Fin L,
      Δ (fun z ↦ prodCorr u L M t (Function.update x j z) y) (x j) =
        ((∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) * (∏ ℓ : Fin M, u t (y ℓ))) *
          Δ (fun z ↦ starRingEnd ℂ (u t z)) (x j) := by
    intro j
    have hfun : (fun z ↦ prodCorr u L M t (Function.update x j z) y) =
        fun z ↦ ((∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) *
          (∏ ℓ : Fin M, u t (y ℓ))) * starRingEnd ℂ (u t z) := by
      ext z
      rw [prodCorr_def, prod_update_factor (fun w ↦ starRingEnd ℂ (u t w)) x j z]
      ring
    rw [hfun, laplacian_const_mul]
  have hLapR : ∀ ℓ : Fin M,
      Δ (fun z ↦ prodCorr u L M t x (Function.update y ℓ z)) (y ℓ) =
        ((∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ k ∈ Finset.univ.erase ℓ, u t (y k))) *
          Δ (u t) (y ℓ) := by
    intro ℓ
    have hfun : (fun z ↦ prodCorr u L M t x (Function.update y ℓ z)) =
        fun z ↦ ((∏ j : Fin L, starRingEnd ℂ (u t (x j))) *
          (∏ k ∈ Finset.univ.erase ℓ, u t (y k))) * u t z := by
      ext z
      rw [prodCorr_def, prod_update_factor (u t) y ℓ z]
      ring
    rw [hfun, laplacian_const_mul]
  simp_rw [hLapL, hLapR, diagInsert_prodCorr]
  have hTermL : ∀ j : Fin L,
      ((∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) * (∏ ℓ : Fin M, u t (y ℓ))) *
        (Complex.I * deriv (fun s ↦ starRingEnd ℂ (u s (x j))) t) =
      (1 / 2 : ℂ) *
        (((∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) * (∏ ℓ : Fin M, u t (y ℓ))) *
          Δ (fun z ↦ starRingEnd ℂ (u t z)) (x j)) -
      (ε : ℂ) * ((starRingEnd ℂ (u t (x j)) * u t (x j)) * prodCorr u L M t x y) := by
    intro j
    rw [(hu.conj_evol t (x j)).2]
    have hprod_j :
        (∏ k ∈ Finset.univ.erase j, starRingEnd ℂ (u t (x k))) * starRingEnd ℂ (u t (x j)) =
          ∏ k : Fin L, starRingEnd ℂ (u t (x k)) := by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun k ↦ starRingEnd ℂ (u t (x k)))
        (Finset.mem_univ j)
    rw [prodCorr_def, ← hprod_j]
    ring
  have hTermR : ∀ ℓ : Fin M,
      ((∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ k ∈ Finset.univ.erase ℓ, u t (y k))) *
        (Complex.I * deriv (fun s ↦ u s (y ℓ)) t) =
      -((1 / 2 : ℂ) *
        (((∏ j : Fin L, starRingEnd ℂ (u t (x j))) * (∏ k ∈ Finset.univ.erase ℓ, u t (y k))) *
          Δ (u t) (y ℓ))) +
      (ε : ℂ) * ((starRingEnd ℂ (u t (y ℓ)) * u t (y ℓ)) * prodCorr u L M t x y) := by
    intro ℓ
    rw [(hu t (y ℓ)).2]
    have hprod_l :
        (∏ k ∈ Finset.univ.erase ℓ, u t (y k)) * u t (y ℓ) = ∏ k : Fin M, u t (y k) := by
      rw [mul_comm]
      exact Finset.mul_prod_erase Finset.univ (fun k ↦ u t (y k)) (Finset.mem_univ ℓ)
    rw [prodCorr_def, ← hprod_l]
    ring
  simp_rw [hTermL, hTermR, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

private lemma laplacian_integral_eq_integral_laplacian {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {G : Vec3 → Ω → ℂ} {x₀ : Vec3} {s : Set Vec3} (hs : IsOpen s)
    (hx₀ : x₀ ∈ s) {bound : ℕ → Ω → ℝ}
    (hG_meas : ∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) →
      AEStronglyMeasurable (fun ω ↦ iteratedFDeriv ℝ i (fun y ↦ G y ω) z) μ)
    (hG_bound : ∀ᵐ ω ∂μ, ∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) →
      ‖iteratedFDeriv ℝ i (fun y ↦ G y ω) z‖ ≤ bound i ω)
    (hbound_int : ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) → Integrable (bound i) μ)
    (hG_smooth : ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun y ↦ G y ω) s) :
    Δ (fun z ↦ ∫ ω, G z ω ∂μ) x₀ = ∫ ω, Δ (fun y ↦ G y ω) x₀ ∂μ := by
  have hftay : HasFTaylorSeriesUpToOn (2 : WithTop ℕ∞) (fun z ↦ ∫ ω, G z ω ∂μ)
      (fun z i ↦ ∫ ω, iteratedFDeriv ℝ i (fun y ↦ G y ω) z ∂μ) s := by
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound hs hG_meas hG_bound hbound_int ?_
    filter_upwards [hG_smooth] with ω hω
    have hft := hω.ftaylorSeriesWithin hs.uniqueDiffOn
    refine hft.congr_series fun k hk z hz ↦ ?_
    exact iteratedFDerivWithin_of_isOpen k hs hz
  have h2 : iteratedFDeriv ℝ 2 (fun z ↦ ∫ ω, G z ω ∂μ) x₀ =
      ∫ ω, iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀ ∂μ := by
    have hEq := (hftay.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hs.uniqueDiffOn hx₀).symm
    rwa [iteratedFDerivWithin_of_isOpen 2 hs hx₀] at hEq
  have hint2 : Integrable (fun ω ↦ iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀) μ := by
    refine (hbound_int 2 (by simp)).mono' (hG_meas x₀ hx₀ 2 (by simp)) ?_
    filter_upwards [hG_bound] with ω hω
    exact hω x₀ hx₀ 2 (by simp)
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hlap1 : Δ (fun z ↦ ∫ ω, G z ω ∂μ) x₀ =
      ∑ d : Fin 3, iteratedFDeriv ℝ 2 (fun z ↦ ∫ ω, G z ω ∂μ) x₀ ![b d, b d] :=
    congrArg (fun g : Vec3 → ℂ ↦ g x₀)
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b)
  have hlap2 : ∀ ω : Ω, Δ (fun y ↦ G y ω) x₀ =
      ∑ d : Fin 3, iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀ ![b d, b d] := fun ω ↦
    congrArg (fun g : Vec3 → ℂ ↦ g x₀)
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b)
  rw [hlap1, h2]
  simp_rw [hlap2]
  have happly : ∀ d : Fin 3,
      (∫ ω, iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀ ∂μ) ![b d, b d] =
        ∫ ω, iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀ ![b d, b d] ∂μ := fun d ↦
    ContinuousMultilinearMap.integral_apply hint2 ![b d, b d]
  have hint_d : ∀ d ∈ (Finset.univ : Finset (Fin 3)),
      Integrable (fun ω ↦ iteratedFDeriv ℝ 2 (fun y ↦ G y ω) x₀ ![b d, b d]) μ := fun d _ ↦
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Vec3) ℂ ![b d, b d]).integrable_comp hint2
  simp_rw [happly]
  exact (MeasureTheory.integral_finsetSum Finset.univ hint_d).symm

/-- **Random-field correlation hierarchy PDE under expectation**:
if sample paths `u · · ω` solve the cubic NLS `IsCubicNLSSolution ε` for `μ`-a.e. `ω`, and the
`(L, M)`-point field products satisfy dominated time-differentiability, dominated `C²` spatial
regularity, and integrability of the `(L + 1, M + 1)` diagonal insertions, then the statistical
correlations `F_{L,M}(x; y; t) = correlationFn μ (u t) L M x y` satisfy
`SatisfiesCorrHierarchy ε F`. -/
theorem correlationFn_satisfiesCorrHierarchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ε : ℝ} {u : ℝ → Vec3 → Ω → ℂ}
    (hu : ∀ᵐ ω ∂μ, IsCubicNLSSolution ε (fun t x ↦ u t x ω))
    (hdt_dom : ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3),
      ∃ s ∈ nhds t, ∃ bound : Ω → ℝ,
        (∀ᶠ r in nhds t, AEStronglyMeasurable (fun ω ↦ prodCorr (fun a z ↦ u a z ω) L M r x y) μ) ∧
        Integrable (fun ω ↦ prodCorr (fun a z ↦ u a z ω) L M t x y) μ ∧
        AEStronglyMeasurable (fun ω ↦ deriv (fun a ↦ prodCorr (fun b z ↦ u b z ω) L M a x y) t) μ ∧
        Integrable bound μ ∧
        (∀ᵐ ω ∂μ, ∀ r ∈ s, ‖deriv (fun a ↦ prodCorr (fun b z ↦ u b z ω) L M a x y) r‖ ≤ bound ω))
    (hlapL_dom : ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3) (j : Fin L),
      ∃ s : Set Vec3, IsOpen s ∧ x j ∈ s ∧ ∃ bound : ℕ → Ω → ℝ,
        (∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) → AEStronglyMeasurable
          (fun ω ↦ iteratedFDeriv ℝ i (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
            (Function.update x j w) y) z) μ) ∧
        (∀ᵐ ω ∂μ, ∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) →
          ‖iteratedFDeriv ℝ i (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
            (Function.update x j w) y) z‖ ≤ bound i ω) ∧
        (∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) → Integrable (bound i) μ) ∧
        (∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
          (Function.update x j w) y) s))
    (hlapR_dom : ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3) (ℓ : Fin M),
      ∃ s : Set Vec3, IsOpen s ∧ y ℓ ∈ s ∧ ∃ bound : ℕ → Ω → ℝ,
        (∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) → AEStronglyMeasurable
          (fun ω ↦ iteratedFDeriv ℝ i (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
            (Function.update y ℓ w)) z) μ) ∧
        (∀ᵐ ω ∂μ, ∀ z ∈ s, ∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) →
          ‖iteratedFDeriv ℝ i (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
            (Function.update y ℓ w)) z‖ ≤ bound i ω) ∧
        (∀ (i : ℕ), i ≤ (2 : WithTop ℕ∞) → Integrable (bound i) μ) ∧
        (∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
          (Function.update y ℓ w)) s))
    (hdiagL_int : ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3) (j : Fin L),
      Integrable (fun ω ↦ diagInsert (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t)
        (x j) x y) μ)
    (hdiagR_int : ∀ (L M : ℕ) (t : ℝ) (x : Fin L → Vec3) (y : Fin M → Vec3) (ℓ : Fin M),
      Integrable (fun ω ↦ diagInsert (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t)
        (y ℓ) x y) μ) :
    SatisfiesCorrHierarchy ε (fun L M t x y ↦ correlationFn μ (u t) L M x y) := by
  intro L M t x y
  have hF_eq : ∀ L' M' s x' y', correlationFn μ (u s) L' M' x' y' =
      ∫ ω, prodCorr (fun a z ↦ u a z ω) L' M' s x' y' ∂μ := fun _ _ _ _ _ ↦ rfl
  simp_rw [hF_eq]
  obtain ⟨s_t, hs_t, bound_t, hF_meas, hF_int, hF'_meas, hbound_t, hbound_le⟩ := hdt_dom L M t x y
  have hdiff_path : ∀ᵐ ω ∂μ, ∀ r ∈ s_t,
      HasDerivAt (fun a ↦ prodCorr (fun b z ↦ u b z ω) L M a x y)
        (deriv (fun a ↦ prodCorr (fun b z ↦ u b z ω) L M a x y) r) r := by
    filter_upwards [hu] with ω hω r _
    exact (hasDerivAt_prodCorr hω L M r x y).differentiableAt.hasDerivAt
  have ⟨hderiv_int, hderiv_I⟩ := _root_.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs_t hF_meas hF_int hF'_meas hbound_le hbound_t hdiff_path
  refine ⟨hderiv_I.differentiableAt, ?_⟩
  rw [hderiv_I.deriv, ← MeasureTheory.integral_const_mul]
  have hLapL_eq : ∀ j : Fin L,
      Δ (fun z ↦ ∫ ω, prodCorr (fun a p ↦ u a p ω) L M t (Function.update x j z) y ∂μ) (x j) =
        ∫ ω, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t (Function.update x j w) y)
          (x j) ∂μ := by
    intro j
    obtain ⟨s, hs, hx, bound, hm, hb, hi, hc⟩ := hlapL_dom L M t x y j
    exact laplacian_integral_eq_integral_laplacian hs hx hm hb hi hc
  have hLapR_eq : ∀ ℓ : Fin M,
      Δ (fun z ↦ ∫ ω, prodCorr (fun a p ↦ u a p ω) L M t x (Function.update y ℓ z) ∂μ) (y ℓ) =
        ∫ ω, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x (Function.update y ℓ w))
          (y ℓ) ∂μ := by
    intro ℓ
    obtain ⟨s, hs, hy, bound, hm, hb, hi, hc⟩ := hlapR_dom L M t x y ℓ
    exact laplacian_integral_eq_integral_laplacian hs hy hm hb hi hc
  have hLapL_int : ∀ j ∈ (Finset.univ : Finset (Fin L)),
      Integrable (fun ω ↦ Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
        (Function.update x j w) y) (x j)) μ := by
    intro j _
    obtain ⟨s, hs, hx, bound, hm, hb, hi, hc⟩ := hlapL_dom L M t x y j
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have h2 : Integrable (fun ω ↦ iteratedFDeriv ℝ 2
        (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t (Function.update x j w) y) (x j)) μ :=
      (hi 2 (by simp)).mono' (hm (x j) hx 2 (by simp))
        (by filter_upwards [hb] with ω hω; exact hω (x j) hx 2 (by simp))
    have hsum : Integrable (fun ω ↦ ∑ d : Fin 3, iteratedFDeriv ℝ 2
        (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t (Function.update x j w) y) (x j)
          ![b d, b d]) μ :=
      integrable_finsetSum Finset.univ fun d _ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Vec3) ℂ ![b d, b d]).integrable_comp
          h2
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (congrArg (fun g : Vec3 → ℂ ↦ g (x j))
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b)).symm
  have hLapR_int : ∀ ℓ ∈ (Finset.univ : Finset (Fin M)),
      Integrable (fun ω ↦ Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
        (Function.update y ℓ w)) (y ℓ)) μ := by
    intro ℓ _
    obtain ⟨s, hs, hy, bound, hm, hb, hi, hc⟩ := hlapR_dom L M t x y ℓ
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    have h2 : Integrable (fun ω ↦ iteratedFDeriv ℝ 2
        (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x (Function.update y ℓ w)) (y ℓ)) μ :=
      (hi 2 (by simp)).mono' (hm (y ℓ) hy 2 (by simp))
        (by filter_upwards [hb] with ω hω; exact hω (y ℓ) hy 2 (by simp))
    have hsum : Integrable (fun ω ↦ ∑ d : Fin 3, iteratedFDeriv ℝ 2
        (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x (Function.update y ℓ w)) (y ℓ)
          ![b d, b d]) μ :=
      integrable_finsetSum Finset.univ fun d _ ↦
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ Vec3) ℂ ![b d, b d]).integrable_comp
          h2
    refine hsum.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (congrArg (fun g : Vec3 → ℂ ↦ g (y ℓ))
      (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b)).symm
  simp_rw [hLapL_eq, hLapR_eq]
  have hdiagL_eq : ∀ j : Fin L,
      diagInsert (fun x' y' ↦ ∫ ω, prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t x' y' ∂μ)
        (x j) x y =
      ∫ ω, diagInsert (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (x j) x y ∂μ := by
    intro j
    rw [diagInsert_apply]
    congr 1 with ω
  have hdiagR_eq : ∀ ℓ : Fin M,
      diagInsert (fun x' y' ↦ ∫ ω, prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t x' y' ∂μ)
        (y ℓ) x y =
      ∫ ω, diagInsert (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (y ℓ) x y ∂μ := by
    intro ℓ
    rw [diagInsert_apply]
    congr 1 with ω
  simp_rw [hdiagL_eq, hdiagR_eq]
  rw [← MeasureTheory.integral_finsetSum Finset.univ hLapL_int,
    ← MeasureTheory.integral_finsetSum Finset.univ hLapR_int,
    ← MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hdiagL_int L M t x y j),
    ← MeasureTheory.integral_finsetSum Finset.univ (fun ℓ _ ↦ hdiagR_int L M t x y ℓ)]
  have hSumL_int : Integrable (fun ω ↦ ∑ j : Fin L, Δ (fun w ↦
      prodCorr (fun a p ↦ u a p ω) L M t (Function.update x j w) y) (x j)) μ :=
    integrable_finsetSum Finset.univ hLapL_int
  have hSumR_int : Integrable (fun ω ↦ ∑ ℓ : Fin M, Δ (fun w ↦
      prodCorr (fun a p ↦ u a p ω) L M t x (Function.update y ℓ w)) (y ℓ)) μ :=
    integrable_finsetSum Finset.univ hLapR_int
  have hSumDL_int : Integrable (fun ω ↦ ∑ j : Fin L, diagInsert
      (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (x j) x y) μ :=
    integrable_finsetSum Finset.univ (fun j _ ↦ hdiagL_int L M t x y j)
  have hSumDR_int : Integrable (fun ω ↦ ∑ ℓ : Fin M, diagInsert
      (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (y ℓ) x y) μ :=
    integrable_finsetSum Finset.univ (fun ℓ _ ↦ hdiagR_int L M t x y ℓ)
  have hSub_int : Integrable (fun ω ↦ (1 / 2 : ℂ) *
      (∑ j : Fin L, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
        (Function.update x j w) y) (x j) -
       ∑ ℓ : Fin M, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
        (Function.update y ℓ w)) (y ℓ))) μ :=
    (hSumL_int.sub hSumR_int).const_mul (1 / 2 : ℂ)
  have hDL_int : Integrable (fun ω ↦ (ε : ℂ) * ∑ j : Fin L, diagInsert
      (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (x j) x y) μ :=
    hSumDL_int.const_mul (ε : ℂ)
  have hDR_int : Integrable (fun ω ↦ (ε : ℂ) * ∑ ℓ : Fin M, diagInsert
      (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (y ℓ) x y) μ :=
    hSumDR_int.const_mul (ε : ℂ)
  have hSubDL_int : Integrable (fun ω ↦ (1 / 2 : ℂ) *
      (∑ j : Fin L, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t
        (Function.update x j w) y) (x j) -
       ∑ ℓ : Fin M, Δ (fun w ↦ prodCorr (fun a p ↦ u a p ω) L M t x
        (Function.update y ℓ w)) (y ℓ)) -
      (ε : ℂ) * ∑ j : Fin L, diagInsert
        (prodCorr (fun a p ↦ u a p ω) (L + 1) (M + 1) t) (x j) x y) μ :=
    hSub_int.sub hDL_int
  rw [← MeasureTheory.integral_sub hSumL_int hSumR_int,
    ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub hSub_int hDL_int,
    ← MeasureTheory.integral_add hSubDL_int hDR_int]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hu] with ω hω
  exact (prodCorr_satisfiesCorrHierarchy hω L M t x y).2

end CorrelationHierarchy

end Papers.arxiv_2605_02540
