module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Probability.Distributions.WickComplex
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Papers.arxiv_2605_02540.Hierarchy

import PaperLib.Probability.Moments.Isserlis
import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Circular Complex Gaussian Initial Data and Isserlis–Wick Correlations

Formalizes the Gaussian initial-data formulas of Section 2 in M. Escobedo and J. J. L. Velázquez,
*On the onset of correlations in Wave Turbulence close to singularities* (`arXiv:2605.02540v1`).

## Main declarations

- `gaussianInitCorrDiag`, `gaussianInitCorrDiag_def`, `gaussianInitCorrDiag_apply`,
  `gaussianInitCorr`, `gaussianInitCorr_def`, `gaussianInitCorr_self`, `gaussianInitCorr_ne`,
  `gaussianInitCorrDiag_two` (`\label{S1E7}`–`\label{S1E9b}`, `\label{S2E8}` at `t = 0`).
- `IsCircularGaussianField`, `isCircularGaussianField_iff`,
  `IsCircularGaussianField.measurable_pair`, `IsCircularGaussianField.cov_symm`.
- `IsCircularGaussianField.integrable_prod`, `IsCircularGaussianField.correlationFn_ne_zero`,
  `IsCircularGaussianField.correlationFn_diag`, `IsCircularGaussianField.correlationFn_eq`
  (Isserlis–Wick derivation for `\label{S1E7}`–`\label{S1E9b}` via `multivariateGaussian 0 S`).
- `complexGaussian_moments_witness`, `exists_translationInvariant_isCircularGaussianField`
  (non-vacuity and translation-invariant `gaussianProcessLaw` witness for `\label{S1E3}`).

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 2 (lines 286–302,
  392–439) and Section 3 (`\label{S2E8}`, lines 934–940).
- Erratum (`\label{S1E9a}`, line 433, `arXiv:2605.02540v1`): prints `y_L` for `y_M` (`L ≠ M`).
-/

public section

namespace Papers.arxiv_2605_02540

open MeasureTheory ProbabilityTheory Complex
open scoped BigOperators RealInnerProductSpace MatrixOrder ComplexConjugate

/-! ### Gaussian initial correlation formulas -/

section GaussianInitCorr

/-- Diagonal `(L, L)` Gaussian initial correlation sum:
`∑_{σ ∈ S_L} ∏_{j=1}^L N₀(x_j - y_{σ(j)})`. -/
noncomputable def gaussianInitCorrDiag (N₀ : Vec3 → ℝ) (L : ℕ) (x y : Fin L → Vec3) : ℂ :=
  ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L, (N₀ (x j - y (σ j)) : ℂ)

/-- Unfolding lemma for `gaussianInitCorrDiag`. -/
theorem gaussianInitCorrDiag_def (N₀ : Vec3 → ℝ) (L : ℕ) (x y : Fin L → Vec3) :
    gaussianInitCorrDiag N₀ L x y =
      ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L, (N₀ (x j - y (σ j)) : ℂ) := by
  rw [gaussianInitCorrDiag]

/-- Evaluation formula for `gaussianInitCorrDiag`. -/
@[simp, grind =]
theorem gaussianInitCorrDiag_apply (N₀ : Vec3 → ℝ) (L : ℕ) (x y : Fin L → Vec3) :
    gaussianInitCorrDiag N₀ L x y =
      ∑ σ : Equiv.Perm (Fin L), ∏ j : Fin L, (N₀ (x j - y (σ j)) : ℂ) := by
  rw [gaussianInitCorrDiag]

/-- Full `(L, M)` Gaussian initial correlation, equal to `gaussianInitCorrDiag` when `L = M` and
`0` when `L ≠ M`. -/
noncomputable def gaussianInitCorr (N₀ : Vec3 → ℝ) (L M : ℕ)
    (x : Fin L → Vec3) (y : Fin M → Vec3) : ℂ :=
  if h : L = M then gaussianInitCorrDiag N₀ L x (fun ℓ ↦ y (h ▸ ℓ)) else 0

/-- Unfolding lemma for `gaussianInitCorr`. -/
theorem gaussianInitCorr_def (N₀ : Vec3 → ℝ) (L M : ℕ)
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    gaussianInitCorr N₀ L M x y =
      if h : L = M then gaussianInitCorrDiag N₀ L x (fun ℓ ↦ y (h ▸ ℓ)) else 0 := by
  rw [gaussianInitCorr]

/-- Diagonal specialization `L = M` of `gaussianInitCorr`. -/
@[simp]
theorem gaussianInitCorr_self (N₀ : Vec3 → ℝ) (L : ℕ) (x y : Fin L → Vec3) :
    gaussianInitCorr N₀ L L x y = gaussianInitCorrDiag N₀ L x y := by simp [gaussianInitCorr_def]

/-- Off-diagonal vanishing `L ≠ M` of `gaussianInitCorr`. -/
@[simp]
theorem gaussianInitCorr_ne (N₀ : Vec3 → ℝ) {L M : ℕ} (h : L ≠ M)
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    gaussianInitCorr N₀ L M x y = 0 := by simp [gaussianInitCorr_def, h]

/-- Explicit `(2, 2)` expansion of `gaussianInitCorrDiag` for Wick pairing decomposition. -/
theorem gaussianInitCorrDiag_two (N₀ : Vec3 → ℝ) (x y : Fin 2 → Vec3) :
    gaussianInitCorrDiag N₀ 2 x y =
      (N₀ (x 0 - y 0) : ℂ) * (N₀ (x 1 - y 1) : ℂ) +
      (N₀ (x 0 - y 1) : ℂ) * (N₀ (x 1 - y 0) : ℂ) := by
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    ext σ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h0 : σ 0 = 0
    · have h1 : σ 1 = 1 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      left; ext i; fin_cases i <;> simp [h0, h1]
    · have h1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      right; ext i; fin_cases i <;> simp [show σ 0 = 1 by omega, h1]
  rw [gaussianInitCorrDiag_def, hperm,
    Finset.sum_pair (fun h ↦ by have := congrArg (· 0) h; simp at this)]
  simp [Fin.prod_univ_two]

end GaussianInitCorr

/-! ### Circular complex Gaussian random fields -/

section CircularGaussianField

/-- A centered circular (proper) complex Gaussian random field `u₀ : Vec3 → Ω → ℂ` on `(Ω, μ)`
with real two-point correlation function `N₀ : Vec3 → ℝ`. -/
structure IsCircularGaussianField {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (u₀ : Vec3 → Ω → ℂ) (N₀ : Vec3 → ℝ) : Prop where
  /-- Every finite marginal of `u₀` is jointly Gaussian as an `ℝ`-linear random vector. -/
  gaussianProcess : ProbabilityTheory.IsGaussianProcess u₀ μ
  /-- Centered mean: `E[u₀(x)] = 0`. -/
  mean_zero : ∀ x : Vec3, ∫ ω, u₀ x ω ∂μ = 0
  /-- Circularity (vanishing pseudocovariance): `E[u₀(x) u₀(y)] = 0`. -/
  pseudo_cov_zero : ∀ x y : Vec3, ∫ ω, u₀ x ω * u₀ y ω ∂μ = 0
  /-- Two-point covariance: `E[u₀*(x) u₀(y)] = N₀(x - y)`. -/
  cov_eq : ∀ x y : Vec3, ∫ ω, starRingEnd ℂ (u₀ x ω) * u₀ y ω ∂μ = (N₀ (x - y) : ℂ)
  /-- Nonnegativity of `N₀`. -/
  nonneg_corr : ∀ z : Vec3, 0 ≤ N₀ z

/-- Unfolding equivalence for `IsCircularGaussianField`. -/
theorem isCircularGaussianField_iff {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u₀ : Vec3 → Ω → ℂ) (N₀ : Vec3 → ℝ) :
    IsCircularGaussianField μ u₀ N₀ ↔
      ProbabilityTheory.IsGaussianProcess u₀ μ ∧
      (∀ x : Vec3, ∫ ω, u₀ x ω ∂μ = 0) ∧
      (∀ x y : Vec3, ∫ ω, u₀ x ω * u₀ y ω ∂μ = 0) ∧
      (∀ x y : Vec3, ∫ ω, starRingEnd ℂ (u₀ x ω) * u₀ y ω ∂μ = (N₀ (x - y) : ℂ)) ∧
      (∀ z : Vec3, 0 ≤ N₀ z) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, h5⟩⟩

/-- Any pair `(u₀ x, u₀ y)` of field evaluations is `μ`-almost everywhere measurable. -/
theorem IsCircularGaussianField.measurable_pair {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (x y : Vec3) :
    AEMeasurable (fun ω ↦ (u₀ x ω, u₀ y ω)) μ :=
  (h.gaussianProcess.hasGaussianLaw_prodMk (s := x) (t := y)).aemeasurable

/-- Reflection symmetry `N₀ (x - y) = N₀ (y - x)` deduced from `cov_eq` and real-valuedness of
`N₀`. -/
theorem IsCircularGaussianField.cov_symm {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (x y : Vec3) :
    N₀ (x - y) = N₀ (y - x) := by
  have hconj := congrArg (starRingEnd ℂ) (h.cov_eq x y)
  rw [← integral_conj, show (fun ω ↦ starRingEnd ℂ (starRingEnd ℂ (u₀ x ω) * u₀ y ω)) =
      fun ω ↦ starRingEnd ℂ (u₀ y ω) * u₀ x ω by ext ω; simp [mul_comm],
    h.cov_eq y x, Complex.conj_ofReal] at hconj
  exact Complex.ofReal_injective hconj.symm

end CircularGaussianField

/-! ### Isserlis–Wick correlation theorem -/

section IsserlisDerivation

private noncomputable def realifyVec {Ω : Type*} (u₀ : Vec3 → Ω → ℂ) (I : Finset Vec3)
    (ω : Ω) : EuclideanSpace ℝ (I × Bool) :=
  WithLp.toLp 2 fun p : I × Bool ↦ if p.2 then (u₀ p.1.1 ω).im else (u₀ p.1.1 ω).re

private lemma map_stdRealGaussianPi_eq_multivariateGaussian_zero {ι : Type*}
    [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ) (e : ι ≃ Fin (Fintype.card ι)) :
    (stdRealGaussianPi (Fintype.card ι)).map
        (fun g : Fin (Fintype.card ι) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 (g ∘ e))) =
      multivariateGaussian 0 S := by
  have hpi : (stdRealGaussianPi (Fintype.card ι)).map
      (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) =
      Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
    rw [stdRealGaussianPi_def]
    exact Measure.pi_map_piCongrLeft e.symm (μ := fun _ : ι ↦ gaussianReal 0 1)
  have hcomp :
      (fun g : Fin (Fintype.card ι) → ℝ ↦
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) (WithLp.toLp 2 (g ∘ e))) =
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)) ∘ (WithLp.toLp 2) ∘
          (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) := by
    have hfn : (fun g : Fin (Fintype.card ι) → ℝ ↦ g ∘ e) =
        (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e.symm) := by
      ext g i; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    ext g; simp [Function.comp_def, ← hfn]
  rw [hcomp, ← Measure.map_map (by fun_prop) (Measurable.comp (by fun_prop) (by fun_prop)),
    ← Measure.map_map (by fun_prop) (by fun_prop), hpi, map_pi_eq_stdGaussian,
    ← TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt]

private lemma isCircularGaussianField_realify_law {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (I : Finset Vec3) :
    let S : Matrix (I × Bool) (I × Bool) ℝ := TauCeti.covMatrix (μ.map (realifyVec u₀ I))
    S.PosSemidef ∧ HasLaw (realifyVec u₀ I) (multivariateGaussian 0 S) μ := by
  classical
  intro S
  let T : (I → ℂ) →L[ℝ] EuclideanSpace ℝ (I × Bool) :=
    { toFun := fun f ↦ WithLp.toLp 2 (fun p : I × Bool ↦ if p.2 then (f p.1).im else (f p.1).re)
      map_add' := fun f g ↦ by ext ⟨i, b⟩; cases b <;> simp
      map_smul' := fun r f ↦ by ext ⟨i, b⟩; cases b <;> simp
      cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun ⟨i, b⟩ ↦ by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop }
  have hΦ_eq : realifyVec u₀ I = T ∘ (fun ω ↦ I.restrict (u₀ · ω)) := by
    ext ω p; simp [realifyVec, T, Finset.restrict_def]
  have hΦ_gauss : HasGaussianLaw (realifyVec u₀ I) μ :=
    hΦ_eq ▸ (h.gaussianProcess.hasGaussianLaw I).map T
  have : IsGaussian (μ.map (realifyVec u₀ I)) := hΦ_gauss.isGaussian_map
  have hmean_map : ∫ v, v ∂(μ.map (realifyVec u₀ I)) = 0 := by
    ext p
    rw [eval_integral_piLp (fun q ↦ IsGaussian.integrable_dual (μ.map (realifyVec u₀ I))
      (EuclideanSpace.proj q)), integral_map hΦ_gauss.aemeasurable (by fun_prop)]
    have hu_int : Integrable (u₀ p.1.1) μ :=
      (h.gaussianProcess.hasGaussianLaw_eval p.1.1).integrable
    cases hp : p.2
    · have hre : (fun ω ↦ realifyVec u₀ I ω p) = fun ω ↦ Complex.reCLM (u₀ p.1.1 ω) := by
        ext ω; simp [realifyVec, hp]
      rw [hre, Complex.reCLM.integral_comp_comm hu_int, h.mean_zero p.1.1, map_zero]; rfl
    · have him : (fun ω ↦ realifyVec u₀ I ω p) = fun ω ↦ Complex.imCLM (u₀ p.1.1 ω) := by
        ext ω; simp [realifyVec, hp]
      rw [him, Complex.imCLM.integral_comp_comm hu_int, h.mean_zero p.1.1, map_zero]; rfl
  have hS : S.PosSemidef :=
    TauCeti.posSemidef_covMatrix (μ.map (realifyVec u₀ I)) IsGaussian.memLp_two_id
  have hmap_eq : μ.map (realifyVec u₀ I) = multivariateGaussian 0 S := by
    apply IsGaussian.ext (by simp [hmean_map])
    ext a b
    rw [TauCeti.covarianceBilin_eq_covMatrix (μ.map (realifyVec u₀ I)) IsGaussian.memLp_two_id a b,
      covarianceBilin_multivariateGaussian hS a b]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, S]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact ⟨hS, ⟨hΦ_gauss.aemeasurable, hmap_eq⟩⟩

private lemma sum_pair_reIm_eq_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {I : Finset Vec3}
    {S : Matrix (I × Bool) (I × Bool) ℝ}
    (hLaw : HasLaw (realifyVec u₀ I) (multivariateGaussian 0 S) μ) (hS : S.PosSemidef)
    (hΦ_int : ∀ p q : I × Bool,
      Integrable (fun ω ↦ realifyVec u₀ I ω p * realifyVec u₀ I ω q) μ)
    (p₁ p₂ : I) (s₁ s₂ : ℂ) :
    ∑ a : Fin (Fintype.card (I × Bool)),
      ((CFC.sqrt S (p₁, false) ((Fintype.equivFin (I × Bool)).symm a) : ℂ) +
        s₁ * (CFC.sqrt S (p₁, true) ((Fintype.equivFin (I × Bool)).symm a) : ℂ)) *
      ((CFC.sqrt S (p₂, false) ((Fintype.equivFin (I × Bool)).symm a) : ℂ) +
        s₂ * (CFC.sqrt S (p₂, true) ((Fintype.equivFin (I × Bool)).symm a) : ℂ)) =
      ∫ ω, ((realifyVec u₀ I ω (p₁, false) : ℂ) + s₁ * (realifyVec u₀ I ω (p₁, true) : ℂ)) *
           ((realifyVec u₀ I ω (p₂, false) : ℂ) +
             s₂ * (realifyVec u₀ I ω (p₂, true) : ℂ)) ∂μ := by
  classical
  let e := Fintype.equivFin (I × Bool)
  let R : Matrix (I × Bool) (I × Bool) ℝ := CFC.sqrt S
  have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have hLaw' : HasLaw (fun ω ↦ WithLp.toLp 2 (fun q : I × Bool ↦ realifyVec u₀ I ω q))
      (multivariateGaussian 0 S) μ := by simpa only [WithLp.toLp_ofLp] using hLaw
  have hcov (q₁ q₂ : I × Bool) :
      ∑ a : Fin (Fintype.card (I × Bool)),
        (R q₁ (e.symm a) : ℂ) * (R q₂ (e.symm a) : ℂ) =
        ∫ ω, (realifyVec u₀ I ω q₁ : ℂ) * (realifyVec u₀ I ω q₂ : ℂ) ∂μ := by
    have hR_sum : ∑ a : Fin (Fintype.card (I × Bool)),
        R q₁ (e.symm a) * R q₂ (e.symm a) = S q₁ q₂ := by
      rw [Fintype.sum_equiv e.symm _ (fun k : I × Bool ↦ R q₁ k * R q₂ k) fun _ ↦ rfl]
      calc ∑ k : I × Bool, R q₁ k * R q₂ k
          = ∑ k : I × Bool, R q₁ k * R k q₂ :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hR_symm.apply k q₂]
        _ = S q₁ q₂ := by rw [← Matrix.mul_apply, CFC.sqrt_mul_sqrt_self S hS.nonneg]
    rw [show ∑ a : Fin (Fintype.card (I × Bool)), (R q₁ (e.symm a) : ℂ) * (R q₂ (e.symm a) : ℂ) =
      (S q₁ q₂ : ℂ) by exact_mod_cast hR_sum,
      ← integral_mul_of_hasLaw_multivariateGaussian_zero hLaw' hS q₁ q₂,
      ← integral_complex_ofReal]
    simp [Complex.ofReal_mul]
  let c (s : ℂ) (b : Bool) : ℂ := if b then s else 1
  have hexp (u : I × Bool → ℂ) :
      ((u (p₁, false) + s₁ * u (p₁, true)) * (u (p₂, false) + s₂ * u (p₂, true))) =
        ∑ b₁ : Bool, ∑ b₂ : Bool, (c s₁ b₁ * c s₂ b₂) * (u (p₁, b₁) * u (p₂, b₂)) := by
    simp [c]; ring
  have hInt (b₁ b₂ : Bool) : Integrable (fun ω ↦ (c s₁ b₁ * c s₂ b₂) *
      ((realifyVec u₀ I ω (p₁, b₁) : ℂ) * (realifyVec u₀ I ω (p₂, b₂) : ℂ))) μ :=
    (by simpa using Complex.ofRealCLM.integrable_comp (hΦ_int (p₁, b₁) (p₂, b₂)) :
      Integrable _ μ).const_mul _
  calc ∑ a, ((R (p₁, false) (e.symm a) : ℂ) + s₁ * (R (p₁, true) (e.symm a) : ℂ)) *
        ((R (p₂, false) (e.symm a) : ℂ) + s₂ * (R (p₂, true) (e.symm a) : ℂ))
      = ∑ a, ∑ b₁ : Bool, ∑ b₂ : Bool, (c s₁ b₁ * c s₂ b₂) *
          ((R (p₁, b₁) (e.symm a) : ℂ) * (R (p₂, b₂) (e.symm a) : ℂ)) :=
        Finset.sum_congr rfl fun a _ ↦ hexp fun q ↦ (R q (e.symm a) : ℂ)
    _ = ∑ b₁ : Bool, ∑ b₂ : Bool, (c s₁ b₁ * c s₂ b₂) *
          ∫ ω, (realifyVec u₀ I ω (p₁, b₁) : ℂ) * (realifyVec u₀ I ω (p₂, b₂) : ℂ) ∂μ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₂ _ ↦ ?_
        rw [← Finset.mul_sum, hcov]
    _ = _ := by
        simp_rw [← integral_const_mul, ← integral_finsetSum _ fun b₂ _ ↦ hInt _ b₂]
        rw [← integral_finsetSum _ fun b₁ _ ↦ integrable_finsetSum _ fun b₂ _ ↦ hInt b₁ b₂]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ (hexp fun q ↦ (realifyVec u₀ I ω q : ℂ)).symm)

private lemma correlationFn_stdRealGaussianPi_bridge {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    let I : Finset Vec3 := (Finset.univ.image x) ∪ (Finset.univ.image y)
    let r : ℕ := Fintype.card (I × Bool)
    ∃ (cX : Fin L → Fin r → ℂ) (cY : Fin M → Fin r → ℂ),
      (∀ j j', ∑ a : Fin r, cX j a * cX j' a = 0) ∧
      (∀ ℓ ℓ', ∑ a : Fin r, cY ℓ a * cY ℓ' a = 0) ∧
      (∀ j ℓ, ∑ a : Fin r, cX j a * cY ℓ a = (N₀ (x j - y ℓ) : ℂ)) ∧
      Integrable (fun ω ↦
        (∏ j : Fin L, starRingEnd ℂ (u₀ (x j) ω)) * (∏ ℓ : Fin M, u₀ (y ℓ) ω)) μ ∧
      correlationFn μ u₀ L M x y =
        ∫ g : Fin r → ℝ,
          (∏ j ∈ (Finset.univ : Finset (Fin L)), ∑ a : Fin r, cX j a * (g a : ℂ)) *
          (∏ ℓ ∈ (Finset.univ : Finset (Fin M)), ∑ a : Fin r, cY ℓ a * (g a : ℂ))
            ∂(stdRealGaussianPi r) := by
  classical
  intro I r
  obtain ⟨hS, hLaw⟩ := isCircularGaussianField_realify_law h I
  let S : Matrix (I × Bool) (I × Bool) ℝ := TauCeti.covMatrix (μ.map (realifyVec u₀ I))
  let e : (I × Bool) ≃ Fin r := Fintype.equivFin (I × Bool)
  let R : Matrix (I × Bool) (I × Bool) ℝ := CFC.sqrt S
  let Ψ : (Fin r → ℝ) → EuclideanSpace ℝ (I × Bool) := fun g ↦
    Matrix.toEuclideanCLM (𝕜 := ℝ) R (WithLp.toLp 2 (g ∘ e))
  have hΨ_cont : Continuous Ψ := (Matrix.toEuclideanCLM (𝕜 := ℝ) R).continuous.comp
    ((PiLp.continuous_toLp 2 (fun _ : I × Bool ↦ ℝ)).comp (by fun_prop))
  have hmap_eq : μ.map (realifyVec u₀ I) = (stdRealGaussianPi r).map Ψ :=
    hLaw.map_eq.trans (map_stdRealGaussianPi_eq_multivariateGaussian_zero S e).symm
  let ix : Fin L → I := fun j ↦
    ⟨x j, Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ j))⟩
  let iy : Fin M → I := fun ℓ ↦
    ⟨y ℓ, Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ ℓ))⟩
  let cX : Fin L → Fin r → ℂ := fun j a ↦
    (R (ix j, false) (e.symm a) : ℂ) + (-Complex.I) * (R (ix j, true) (e.symm a) : ℂ)
  let cY : Fin M → Fin r → ℂ := fun ℓ a ↦
    (R (iy ℓ, false) (e.symm a) : ℂ) + Complex.I * (R (iy ℓ, true) (e.symm a) : ℂ)
  have hΦ_int : ∀ p q : I × Bool,
      Integrable (fun ω ↦ realifyVec u₀ I ω p * realifyVec u₀ I ω q) μ := fun p q ↦ by
    have hLaw' : HasLaw (fun ω ↦ WithLp.toLp 2 (fun k : I × Bool ↦ realifyVec u₀ I ω k))
        (multivariateGaussian 0 S) μ := by simpa only [WithLp.toLp_ofLp] using hLaw
    simpa using integrable_prod_of_hasLaw_multivariateGaussian_zero hLaw'
      ({false, true} : Finset Bool) (fun b ↦ if b then q else p)
  have hreIm_sub (z : I) (ω : Ω) :
      (realifyVec u₀ I ω (z, false) : ℂ) + (-Complex.I) * (realifyVec u₀ I ω (z, true) : ℂ) =
        starRingEnd ℂ (u₀ z.1 ω) := by apply Complex.ext <;> simp [realifyVec]
  have hreIm_add (z : I) (ω : Ω) :
      (realifyVec u₀ I ω (z, false) : ℂ) + Complex.I * (realifyVec u₀ I ω (z, true) : ℂ) =
        u₀ z.1 ω := by apply Complex.ext <;> simp [realifyVec]
  have hXX : ∀ j j', ∑ a : Fin r, cX j a * cX j' a = 0 := fun j j' ↦ by
    have hsum := sum_pair_reIm_eq_integral hLaw hS hΦ_int (ix j) (ix j') (-Complex.I) (-Complex.I)
    simp_rw [hreIm_sub] at hsum
    rw [show ∫ ω, starRingEnd ℂ (u₀ (ix j).1 ω) * starRingEnd ℂ (u₀ (ix j').1 ω) ∂μ =
        starRingEnd ℂ (∫ ω, u₀ (x j) ω * u₀ (x j') ω ∂μ) by
      rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_); simp [ix],
      h.pseudo_cov_zero (x j) (x j'), map_zero] at hsum; exact hsum
  have hYY : ∀ ℓ ℓ', ∑ a : Fin r, cY ℓ a * cY ℓ' a = 0 := fun ℓ ℓ' ↦ by
    have hsum := sum_pair_reIm_eq_integral hLaw hS hΦ_int (iy ℓ) (iy ℓ') Complex.I Complex.I
    simp_rw [hreIm_add] at hsum; exact hsum.trans (h.pseudo_cov_zero (y ℓ) (y ℓ'))
  have hXY : ∀ j ℓ, ∑ a : Fin r, cX j a * cY ℓ a = (N₀ (x j - y ℓ) : ℂ) := fun j ℓ ↦ by
    have hsum := sum_pair_reIm_eq_integral hLaw hS hΦ_int (ix j) (iy ℓ) (-Complex.I) Complex.I
    simp_rw [hreIm_sub, hreIm_add] at hsum; exact hsum.trans (h.cov_eq (x j) (y ℓ))
  let F : EuclideanSpace ℝ (I × Bool) → ℂ := fun v ↦
    (∏ j : Fin L, ((v (ix j, false) : ℂ) + (-Complex.I) * (v (ix j, true) : ℂ))) *
    (∏ ℓ : Fin M, ((v (iy ℓ, false) : ℂ) + Complex.I * (v (iy ℓ, true) : ℂ)))
  have hF_cont : Continuous F := by fun_prop
  have hF_Φ : (fun ω ↦ F (realifyVec u₀ I ω)) =
      fun ω ↦ (∏ j : Fin L, starRingEnd ℂ (u₀ (x j) ω)) * (∏ ℓ : Fin M, u₀ (y ℓ) ω) := by
    ext ω; dsimp only [F]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ ↦ hreIm_sub (ix j) ω)
      (Finset.prod_congr rfl fun ℓ _ ↦ hreIm_add (iy ℓ) ω)
  have hF_Ψ : (fun g : Fin r → ℝ ↦ F (Ψ g)) = fun g ↦
      (∏ j ∈ (Finset.univ : Finset (Fin L)), ∑ a : Fin r, cX j a * (g a : ℂ)) *
      (∏ ℓ ∈ (Finset.univ : Finset (Fin M)), ∑ a : Fin r, cY ℓ a * (g a : ℂ)) := by
    ext g
    have hcoord (p : I × Bool) : (Ψ g p : ℂ) = ∑ a : Fin r, (R p (e.symm a) : ℂ) * (g a : ℂ) := by
      rw [show Ψ g p = ∑ q : I × Bool, R p q * g (e q) from
        Matrix.toEuclideanCLM_apply_apply R (WithLp.toLp 2 (g ∘ e)) p, Complex.ofReal_sum]
      exact Fintype.sum_equiv e _
        (fun a ↦ (R p (e.symm a) : ℂ) * (g a : ℂ)) fun q ↦ by simp [Complex.ofReal_mul]
    simp only [F]; congr 1 <;> refine Finset.prod_congr rfl fun j _ ↦ ?_
    · rw [hcoord, hcoord, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [cX]; ring
    · rw [hcoord, hcoord, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by dsimp only [cY]; ring
  have hint_g : Integrable (fun g : Fin r → ℝ ↦ F (Ψ g)) (stdRealGaussianPi r) := by
    rw [hF_Ψ]
    refine (integrable_prod_finset_linForm_stdRealGaussianPi (Finset.univ : Finset (Fin L ⊕ Fin M))
      (Sum.elim cX cY)).congr (ae_of_all _ fun g ↦ ?_)
    dsimp only; rw [Fintype.prod_sum_type]; rfl
  have hint_ω : Integrable (fun ω ↦
      (∏ j : Fin L, starRingEnd ℂ (u₀ (x j) ω)) * (∏ ℓ : Fin M, u₀ (y ℓ) ω)) μ := by
    rw [← hF_Φ]
    refine (integrable_map_measure hF_cont.aestronglyMeasurable hLaw.aemeasurable).mp ?_
    rw [hmap_eq]; exact (integrable_map_measure hF_cont.aestronglyMeasurable
      hΨ_cont.measurable.aemeasurable).mpr hint_g
  refine ⟨cX, cY, hXX, hYY, hXY, hint_ω, ?_⟩
  rw [correlationFn_def, ← hF_Φ,
    ← integral_map hLaw.aemeasurable hF_cont.aestronglyMeasurable, hmap_eq,
    integral_map hΨ_cont.measurable.aemeasurable hF_cont.aestronglyMeasurable, hF_Ψ]

/-- Any finite `(L, M)`-point field product `∏_{j} u₀*(x_j) · ∏_{ℓ} u₀(y_ℓ)` of a circular
Gaussian field is integrable under `μ`. -/
theorem IsCircularGaussianField.integrable_prod {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    Integrable (fun ω ↦
      (∏ j : Fin L, starRingEnd ℂ (u₀ (x j) ω)) * (∏ ℓ : Fin M, u₀ (y ℓ) ω)) μ := by
  obtain ⟨_, _, _, _, _, hint_ω, _⟩ := correlationFn_stdRealGaussianPi_bridge h L M x y
  exact hint_ω

/-- Vanishing of off-diagonal Gaussian correlations: for a circular complex Gaussian field `u₀`,
`correlationFn μ u₀ L M x y = 0` whenever `L ≠ M`. -/
theorem IsCircularGaussianField.correlationFn_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) {L M : ℕ} (hLM : L ≠ M)
    (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u₀ L M x y = 0 := by
  obtain ⟨cX, cY, hXX, hYY, _, _, heq⟩ := correlationFn_stdRealGaussianPi_bridge h L M x y
  rw [heq]
  exact integral_mul_prod_linForm_eq_zero_of_card_ne cX cY hXX hYY
    (Finset.univ : Finset (Fin L)) (Finset.univ : Finset (Fin M)) (by simpa using hLM)

/-- Diagonal Gaussian Isserlis–Wick formula: for any circular complex Gaussian field `u₀` with
covariance `N₀`, `correlationFn μ u₀ L L x y = ∑_{σ ∈ S_L} ∏_{j=1}^L N₀(x_j - y_{σ(j)})`. -/
theorem IsCircularGaussianField.correlationFn_diag {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (L : ℕ) (x y : Fin L → Vec3) :
    correlationFn μ u₀ L L x y = gaussianInitCorrDiag N₀ L x y := by
  obtain ⟨cX, cY, hXX, hYY, hXY, _, heq⟩ := correlationFn_stdRealGaussianPi_bridge h L L x y
  let B : Matrix (Fin L) (Fin L) ℂ := Matrix.of fun j ℓ ↦ (N₀ (x j - y ℓ) : ℂ)
  rw [heq, integral_mul_prod_linForm_eq_permanent cX cY hXX hYY B (fun j ℓ ↦ (hXY j ℓ).symm)
    Finset.univ Finset.univ (Equiv.refl _), ← Matrix.permanent_transpose, Matrix.permanent,
    gaussianInitCorrDiag_def]
  let eUniv : (Finset.univ : Finset (Fin L)) ≃ Fin L :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  exact Fintype.sum_equiv (Equiv.permCongr eUniv) _ _ fun σ ↦
    Fintype.prod_equiv eUniv _ _ fun j ↦ by simp [eUniv, B]

/-- Full `(L, M)` Isserlis–Wick theorem: for any circular complex Gaussian field `u₀` with
covariance `N₀`, `correlationFn μ u₀ L M x y = gaussianInitCorr N₀ L M x y`. -/
theorem IsCircularGaussianField.correlationFn_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {u₀ : Vec3 → Ω → ℂ} {N₀ : Vec3 → ℝ}
    (h : IsCircularGaussianField μ u₀ N₀) (L M : ℕ) (x : Fin L → Vec3) (y : Fin M → Vec3) :
    correlationFn μ u₀ L M x y = gaussianInitCorr N₀ L M x y := by
  by_cases hLM : L = M
  · subst hLM; simp [h.correlationFn_diag]
  · rw [h.correlationFn_ne_zero hLM, gaussianInitCorr_ne _ hLM]

end IsserlisDerivation

/-! ### Non-vacuity and translation-invariant Gaussian field witnesses -/

section Witnesses

private lemma circular_pair_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Vec3 → Ω → ℝ}
    (hX1 : ∀ x, Integrable (X x) μ) (hY1 : ∀ x, Integrable (Y x) μ)
    (hX2 : ∀ x, MemLp (X x) 2 μ) (hY2 : ∀ x, MemLp (Y x) 2 μ)
    (hmeanX : ∀ x, ∫ ω, X x ω ∂μ = 0) (hmeanY : ∀ x, ∫ ω, Y x ω ∂μ = 0)
    {N₀ : Vec3 → ℝ}
    (hXX : ∀ x y, ∫ ω, X x ω * X y ω ∂μ = N₀ (x - y))
    (hYY : ∀ x y, ∫ ω, Y x ω * Y y ω ∂μ = N₀ (x - y))
    (hXY : ∀ x y, ∫ ω, X x ω * Y y ω ∂μ = 0)
    (hYX : ∀ x y, ∫ ω, Y x ω * X y ω ∂μ = 0) :
    let u₀ : Vec3 → Ω → ℂ := fun x ω ↦
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((X x ω : ℂ) + Complex.I * (Y x ω : ℂ))
    (∀ x, ∫ ω, u₀ x ω ∂μ = 0) ∧
    (∀ x y, ∫ ω, u₀ x ω * u₀ y ω ∂μ = 0) ∧
    (∀ x y, ∫ ω, starRingEnd ℂ (u₀ x ω) * u₀ y ω ∂μ = (N₀ (x - y) : ℂ)) := by
  intro u₀
  let s2 : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hs2_sq : s2 * s2 = (2 : ℂ)⁻¹ := by
    dsimp only [s2]; rw [← Complex.ofReal_mul, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hmulC (A B : Vec3 → Ω → ℝ) (hA : ∀ x, MemLp (A x) 2 μ) (hB : ∀ x, MemLp (B x) 2 μ)
      (x y : Vec3) : Integrable (fun ω ↦ (A x ω : ℂ) * (B y ω : ℂ)) μ := by
    simpa using Complex.ofRealCLM.integrable_comp ((hA x).integrable_mul (hB y))
  have hcovC (A B : Vec3 → Ω → ℝ) (x y : Vec3) :
      ∫ ω, (A x ω : ℂ) * (B y ω : ℂ) ∂μ = ((∫ ω, A x ω * B y ω ∂μ : ℝ) : ℂ) := by
    simp_rw [← Complex.ofReal_mul]; exact integral_complex_ofReal
  have hcomb (a b c d : ℂ) (x y : Vec3) :
      ∫ ω, a * ((X x ω : ℂ) * (X y ω : ℂ)) + b * ((Y x ω : ℂ) * (Y y ω : ℂ)) +
          c * ((X x ω : ℂ) * (Y y ω : ℂ)) + d * ((Y x ω : ℂ) * (X y ω : ℂ)) ∂μ =
        (a + b) * (N₀ (x - y) : ℂ) := by
    rw [integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, hcovC X X, hcovC Y Y, hcovC X Y, hcovC Y X,
      hXX, hYY, hXY, hYX]
    · simp; ring
    all_goals first
      | exact (hmulC _ _ hX2 hX2 x y).const_mul _
      | exact (hmulC _ _ hY2 hY2 x y).const_mul _
      | exact (hmulC _ _ hX2 hY2 x y).const_mul _
      | exact (hmulC _ _ hY2 hX2 x y).const_mul _
      | exact ((hmulC _ _ hX2 hX2 x y).const_mul _).add ((hmulC _ _ hY2 hY2 x y).const_mul _)
      | exact (((hmulC _ _ hX2 hX2 x y).const_mul _).add
          ((hmulC _ _ hY2 hY2 x y).const_mul _)).add ((hmulC _ _ hX2 hY2 x y).const_mul _)
  refine ⟨fun x ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · have hi0 : Integrable (fun ω ↦ (X x ω : ℂ)) μ := Complex.ofRealCLM.integrable_comp (hX1 x)
    have hi1 : Integrable (fun ω ↦ Complex.I * (Y x ω : ℂ)) μ :=
      (Complex.ofRealCLM.integrable_comp (hY1 x)).const_mul Complex.I
    rw [show (fun ω ↦ u₀ x ω) = fun ω ↦ s2 * ((X x ω : ℂ) + Complex.I * (Y x ω : ℂ)) from rfl,
      integral_const_mul, integral_add hi0 hi1, integral_const_mul,
      show ∫ ω, (X x ω : ℂ) ∂μ = 0 by rw [integral_complex_ofReal, hmeanX x]; rfl,
      show ∫ ω, (Y x ω : ℂ) ∂μ = 0 by rw [integral_complex_ofReal, hmeanY x]; rfl]
    simp
  · rw [show (fun ω ↦ u₀ x ω * u₀ y ω) = fun ω ↦ (s2 * s2) *
        (1 * ((X x ω : ℂ) * (X y ω : ℂ)) + (-1) * ((Y x ω : ℂ) * (Y y ω : ℂ)) +
          Complex.I * ((X x ω : ℂ) * (Y y ω : ℂ)) + Complex.I * ((Y x ω : ℂ) * (X y ω : ℂ))) by
        ext ω; dsimp only [u₀, s2]
        calc _ = (s2 * s2) * ((X x ω : ℂ) * (X y ω : ℂ) + Complex.I ^ 2 *
                ((Y x ω : ℂ) * (Y y ω : ℂ)) + Complex.I * ((X x ω : ℂ) * (Y y ω : ℂ)) +
                Complex.I * ((Y x ω : ℂ) * (X y ω : ℂ))) := by ring
          _ = _ := by rw [Complex.I_sq]; ring,
      integral_const_mul, hcomb]
    simp
  · rw [show (fun ω ↦ starRingEnd ℂ (u₀ x ω) * u₀ y ω) = fun ω ↦ (s2 * s2) *
        (1 * ((X x ω : ℂ) * (X y ω : ℂ)) + 1 * ((Y x ω : ℂ) * (Y y ω : ℂ)) +
          Complex.I * ((X x ω : ℂ) * (Y y ω : ℂ)) +
          (-Complex.I) * ((Y x ω : ℂ) * (X y ω : ℂ))) by
        ext ω; simp only [u₀, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
        calc _ = (s2 * s2) * ((X x ω : ℂ) * (X y ω : ℂ) - Complex.I ^ 2 *
                ((Y x ω : ℂ) * (Y y ω : ℂ)) + Complex.I * ((X x ω : ℂ) * (Y y ω : ℂ)) +
                (-Complex.I) * ((Y x ω : ℂ) * (X y ω : ℂ))) := by ring
          _ = _ := by rw [Complex.I_sq]; ring,
      integral_const_mul, hcomb, hs2_sq]
    norm_num; ring

/-- Concrete 1-point circular complex Gaussian witness under `stdRealGaussianPi 2`:
`u₀(x, g) = (√2)⁻¹ (g₀ + i g₁)` forms an `IsCircularGaussianField` with `N₀ ≡ 1`, nonzero
`(2, 2)` correlation `2`, and zero `(2, 0)` correlation. -/
theorem complexGaussian_moments_witness :
    let u₀ : Vec3 → (Fin 2 → ℝ) → ℂ := fun _ g ↦
      (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((g 0 : ℂ) + Complex.I * (g 1 : ℂ))
    IsCircularGaussianField (stdRealGaussianPi 2) u₀ (fun _ ↦ 1) ∧
    correlationFn (stdRealGaussianPi 2) u₀ 2 2 (fun _ ↦ 0) (fun _ ↦ 0) = 2 ∧
    correlationFn (stdRealGaussianPi 2) u₀ 2 0 (fun _ ↦ 0) Fin.elim0 = 0 := by
  intro u₀
  have hgauss_pi : IsGaussian (stdRealGaussianPi 2) := by
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin 2))).map
        (EuclideanSpace.equiv (Fin 2) ℝ) = stdRealGaussianPi 2 := by
      rw [← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop),
        show ((EuclideanSpace.equiv (Fin 2) ℝ) ∘ WithLp.toLp 2 :
          (Fin 2 → ℝ) → (Fin 2 → ℝ)) = id by ext g i; simp,
        Measure.map_id, stdRealGaussianPi_def]
    rw [← hmap]; infer_instance
  let s2 : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
  have hGP : ProbabilityTheory.IsGaussianProcess u₀ (stdRealGaussianPi 2) := ⟨fun I ↦ by
    let L : (Fin 2 → ℝ) →L[ℝ] (I → ℂ) :=
      { toFun := fun g _ ↦ s2 * ((g 0 : ℂ) + Complex.I * (g 1 : ℂ))
        map_add' := fun g h ↦ by ext _; simp; ring
        map_smul' := fun r g ↦ by ext _; simp [Algebra.smul_def]; ring
        cont := by fun_prop }
    exact (IsGaussian.hasGaussianLaw_id (μ := stdRealGaussianPi 2)).map L⟩
  have hcoord_law (i : Fin 2) :
      HasGaussianLaw (fun g : Fin 2 → ℝ ↦ g i) (stdRealGaussianPi 2) :=
    (IsGaussian.hasGaussianLaw_id (μ := stdRealGaussianPi 2)).map
      (ContinuousLinearMap.proj (R := ℝ) i)
  have hcoord_mean (i : Fin 2) : ∫ g : Fin 2 → ℝ, g i ∂(stdRealGaussianPi 2) = 0 := by
    apply Complex.ofReal_injective; rw [← integral_complex_ofReal, Complex.ofReal_zero]
    let c₁ : Fin (2 * 0 + 1) → Fin 2 → ℂ := fun _ a ↦ if a = i then 1 else 0
    rw [show (fun g : Fin 2 → ℝ ↦ (g i : ℂ)) = fun g ↦ ∏ j, linForm c₁ j g by
      ext g; simp [linForm_apply, c₁]]
    exact integral_prod_linForm_stdRealGaussianPi_of_odd (E := 0) c₁
  have hcoord_cov (i j : Fin 2) :
      ∫ g : Fin 2 → ℝ, g i * g j ∂(stdRealGaussianPi 2) = if i = j then 1 else 0 := by
    apply Complex.ofReal_injective; rw [← integral_complex_ofReal]
    let c₂ : Fin 2 → Fin 2 → ℂ := ![fun a ↦ if a = i then 1 else 0, fun a ↦ if a = j then 1 else 0]
    rw [show (fun g : Fin 2 → ℝ ↦ ((g i * g j : ℝ) : ℂ)) =
        fun g ↦ linForm c₂ 0 g * linForm c₂ 1 g by
          ext g; simp [linForm_apply, c₂, Complex.ofReal_mul],
      integral_mul_linForm_stdRealGaussianPi, pairCov_apply]
    by_cases hij : i = j <;> simp [c₂, hij, eq_comm]
  obtain ⟨hmean, hpseudo, hcov⟩ := circular_pair_moments
    (X := fun _ (g : Fin 2 → ℝ) ↦ g 0) (Y := fun _ (g : Fin 2 → ℝ) ↦ g 1)
    (fun _ ↦ (hcoord_law 0).integrable) (fun _ ↦ (hcoord_law 1).integrable)
    (fun _ ↦ (hcoord_law 0).memLp_two) (fun _ ↦ (hcoord_law 1).memLp_two)
    (fun _ ↦ hcoord_mean 0) (fun _ ↦ hcoord_mean 1) (N₀ := fun _ ↦ 1)
    (fun _ _ ↦ by simpa using hcoord_cov 0 0) (fun _ _ ↦ by simpa using hcoord_cov 1 1)
    (fun _ _ ↦ by simpa using hcoord_cov 0 1) (fun _ _ ↦ by simpa using hcoord_cov 1 0)
  have hField : IsCircularGaussianField (stdRealGaussianPi 2) u₀ (fun _ ↦ 1) :=
    ⟨hGP, hmean, hpseudo, hcov, fun _ ↦ zero_le_one⟩
  refine ⟨hField, ?_, hField.correlationFn_ne_zero (by decide) _ _⟩
  rw [hField.correlationFn_diag, gaussianInitCorrDiag_two]; norm_num

private lemma gaussian_vec3_bochner (h : Vec3) :
    (Real.exp (-‖h‖ ^ 2 / 2) : ℂ) =
      ∫ ξ : Vec3, Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) := by
  have hI := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace (ι := Fin 3)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I h
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm : (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (Fintype.card (Fin 3) / 2 : ℂ) = 1 := by
    rw [Fintype.card_fin, show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_cpow hpi.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpi.ne'),
      show ((-(3 : ℝ) / 2 : ℝ) : ℂ) + ((3 : ℕ) : ℂ) / 2 = 0 by push_cast; ring, Complex.cpow_zero]
  rw [show ∫ ξ : Vec3, Complex.exp ((⟪h, ξ⟫ : ℂ) * Complex.I) *
        (((2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) * ∫ ξ : Vec3,
        Complex.exp (-(1 / 2 : ℂ) * (‖ξ‖ : ℂ) ^ 2 + Complex.I * (⟪h, ξ⟫ : ℂ)) by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
      rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc,
        mul_comm (Complex.exp _) (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ), mul_assoc,
        ← Complex.exp_add]
      congr 2; push_cast; ring,
    hI, ← mul_assoc, hnorm, one_mul,
    show Complex.I ^ 2 * (‖h‖ : ℂ) ^ 2 / (4 * (1 / 2 : ℂ)) = ((-‖h‖ ^ 2 / 2 : ℝ) : ℂ) by
      rw [Complex.I_sq]; push_cast; ring, ← Complex.ofReal_exp]

private lemma gaussian_vec3_rapid_decay (m : ℕ) (ξ : Vec3) :
    (1 + ‖ξ‖) ^ m * Real.exp (-‖ξ‖ ^ 2 / 2) ≤ 4 ^ m * (m.factorial : ℝ) := by
  rw [mul_comm]
  by_cases hr : ‖ξ‖ ≤ 1
  · have h1 : (1 + ‖ξ‖) ^ m ≤ 4 ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
    have h2 : Real.exp (-‖ξ‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h4 : (1 : ℝ) ≤ (m.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos m)
    nlinarith [Real.exp_nonneg (-‖ξ‖ ^ 2 / 2), pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) m]
  · have h1 : (1 + ‖ξ‖) ^ m ≤ 4 ^ m * (‖ξ‖ ^ 2 / 2) ^ m := calc
      (1 + ‖ξ‖) ^ m ≤ (2 * ‖ξ‖) ^ m :=
        pow_le_pow_left₀ (by positivity) (by linarith [lt_of_not_ge hr]) m
      _ = 2 ^ m * ‖ξ‖ ^ m := mul_pow 2 ‖ξ‖ m
      _ ≤ 2 ^ m * ‖ξ‖ ^ (2 * m) := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (lt_of_not_ge hr).le (by omega)) (by positivity)
      _ = 4 ^ m * (‖ξ‖ ^ 2 / 2) ^ m := by rw [← mul_pow, pow_mul, ← mul_pow]; congr 1; ring
    have h5 : Real.exp (-‖ξ‖ ^ 2 / 2) * (‖ξ‖ ^ 2 / 2) ^ m ≤ (m.factorial : ℝ) := by
      rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
      exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
        (Real.pow_div_factorial_le_exp (x := ‖ξ‖ ^ 2 / 2) (by positivity) m)
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-‖ξ‖ ^ 2 / 2)),
      mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 4 ^ m by positivity)]

private lemma integrable_gaussian_vec3 :
    Integrable (fun ξ : Vec3 ↦ Real.exp (-‖ξ‖ ^ 2 / 2)) := by
  refine ((integrable_one_add_norm (r := 4) (by simp; norm_num)).const_mul
    (4 ^ 4 * (Nat.factorial 4 : ℝ))).mono' (by fun_prop) (Filter.Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),
    show (-(4 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact gaussian_vec3_rapid_decay 4 ξ

private lemma isCovarianceKernel_gaussian_vec3 :
    IsCovarianceKernel fun x y : Vec3 ↦ Real.exp (-‖x - y‖ ^ 2 / 2) := by
  let g : Vec3 → ℝ := fun ξ ↦ (2 * Real.pi) ^ (-(3 : ℝ) / 2) * Real.exp (-‖ξ‖ ^ 2 / 2)
  have hg_int : Integrable (fun ξ ↦ (g ξ : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (integrable_gaussian_vec3.const_mul _)
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simp [norm_sub_rev]) fun c ↦ ?_
  let φ (x ξ : Vec3) : ℂ := Complex.exp ((⟪x, ξ⟫ : ℂ) * Complex.I)
  let S (ξ : Vec3) : ℝ := ‖∑ i : I, (c i : ℂ) * φ i.1 ξ‖ ^ 2 * g ξ
  have hint_ij (i j : I) : Integrable (fun ξ ↦
      ((c i : ℂ) * φ i.1 ξ) * starRingEnd ℂ ((c j : ℂ) * φ j.1 ξ) * (g ξ : ℂ)) :=
    (hg_int.norm.const_mul (‖(c i : ℂ)‖ * ‖(c j : ℂ)‖)).mono' (by dsimp only [φ]; fun_prop)
      (Filter.Eventually.of_forall fun ξ ↦ by simp [φ, Complex.norm_exp_ofReal_mul_I])
  have hpt (ξ : Vec3) :
      (∑ i : I, ∑ j : I,
        ((c i : ℂ) * φ i.1 ξ) * starRingEnd ℂ ((c j : ℂ) * φ j.1 ξ) * (g ξ : ℂ)) =
      ((S ξ : ℝ) : ℂ) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.sum_mul_sum, ← map_sum, Complex.mul_conj']
    dsimp only [S]; push_cast; rfl
  have hterm (i j : I) :
      (c i : ℂ) * (Real.exp (-‖i.1 - j.1‖ ^ 2 / 2) : ℂ) * (c j : ℂ) =
        ∫ ξ, ((c i : ℂ) * φ i.1 ξ) * starRingEnd ℂ ((c j : ℂ) * φ j.1 ξ) * (g ξ : ℂ) := by
    rw [gaussian_vec3_bochner (i.1 - j.1), ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only [φ, g]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, show Complex.exp ((⟪i.1 - j.1, ξ⟫ : ℂ) * Complex.I) =
        Complex.exp ((⟪i.1, ξ⟫ : ℂ) * Complex.I) *
          Complex.exp ((⟪j.1, ξ⟫ : ℂ) * -Complex.I) by
        rw [← Complex.exp_add]; congr 1; rw [inner_sub_left]; push_cast; ring]
    ring
  have hq_eq : ((star c ⬝ᵥ (Matrix.mulVec (Matrix.of fun i j : I ↦
        Real.exp (-‖i.1 - j.1‖ ^ 2 / 2)) c) : ℝ) : ℂ) = ((∫ ξ, S ξ : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine Eq.trans ?_ (integral_congr_ae (Filter.Eventually.of_forall hpt))
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← hterm i j]; ring
  rw [Complex.ofReal_inj.mp hq_eq]
  exact integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (by positivity)

private lemma isCovarianceKernel_diagGaussian_vec3 :
    IsCovarianceKernel fun p q : Bool × Vec3 ↦
      if p.1 = q.1 then Real.exp (-‖p.2 - q.2‖ ^ 2 / 2) else 0 := fun I ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by
      simp only [Matrix.of_apply, star_trivial, eq_comm (a := i.1.1), norm_sub_rev]) fun c ↦ ?_
  rw [show star c ⬝ᵥ (Matrix.mulVec (Matrix.of fun i j : I ↦
        if i.1.1 = j.1.1 then Real.exp (-‖i.1.2 - j.1.2‖ ^ 2 / 2) else 0) c) =
      ∑ b : Bool, star (fun i : I ↦ if i.1.1 = b then c i else 0) ⬝ᵥ
        (Matrix.mulVec (Matrix.of fun i j : I ↦ Real.exp (-‖i.1.2 - j.1.2‖ ^ 2 / 2))
          (fun i : I ↦ if i.1.1 = b then c i else 0)) by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, Fintype.sum_bool, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      cases i.1.1 <;> cases j.1.1 <;> simp]
  exact Finset.sum_nonneg fun b _ ↦
    ((isCovarianceKernel_gaussian_vec3.comp Prod.snd) I).dotProduct_mulVec_nonneg _

/-- **Existence of a translation-invariant circular Gaussian random field**:
for the isotropic Gaussian correlation `N₀(z) = exp(-|z|² / 2)` (`N₀(0) = 1`, strictly positive,
integrable, and rapidly decaying), there exists a canonical probability space `(Ω, μ)` and
centered circular Gaussian random field `u₀ : Vec3 → Ω → ℂ` realized via `gaussianProcessLaw`
whose law is invariant under every spatial translation `x ↦ x + a`. -/
theorem exists_translationInvariant_isCircularGaussianField :
    let N₀ : Vec3 → ℝ := fun z ↦ Real.exp (-‖z‖ ^ 2 / 2)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (u₀ : Vec3 → Ω → ℂ),
      IsCircularGaussianField μ u₀ N₀ ∧
      N₀ 0 = 1 ∧
      (∀ z : Vec3, 0 < N₀ z) ∧
      Integrable N₀ ∧
      (∀ m : ℕ, ∃ C > 0, ∀ z : Vec3, (1 + ‖z‖) ^ m * N₀ z ≤ C) ∧
      (∀ a : Vec3, ∃ T : Ω ≃ᵐ Ω,
        MeasurePreserving T μ μ ∧ ∀ x ω, u₀ (x + a) ω = u₀ x (T ω)) := by
  intro N₀
  let Ω : Type := (Bool × Vec3) → ℝ
  let K' : (Bool × Vec3) → (Bool × Vec3) → ℝ :=
    fun p q ↦ if p.1 = q.1 then Real.exp (-‖p.2 - q.2‖ ^ 2 / 2) else 0
  have hK' : IsCovarianceKernel K' := isCovarianceKernel_diagGaussian_vec3
  let μ : Measure Ω := gaussianProcessLaw 0 K' hK'
  let s2 : ℂ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
  let u₀ : Vec3 → Ω → ℂ := fun x ω ↦ s2 * ((ω (false, x) : ℂ) + Complex.I * (ω (true, x) : ℂ))
  have hGP_coord : IsGaussianProcess (fun t (ω : Ω) ↦ ω t) μ :=
    isGaussianProcess_eval_gaussianProcessLaw 0 K' hK'
  have hmean_coord (t : Bool × Vec3) : ∫ ω : Ω, ω t ∂μ = 0 :=
    integral_eval_gaussianProcessLaw 0 K' hK' t
  have hcov_coord (p q : Bool × Vec3) : ∫ ω : Ω, ω p * ω q ∂μ = K' p q := by
    simpa [covariance, hmean_coord p, hmean_coord q] using
      covariance_eval_gaussianProcessLaw 0 K' hK' p q
  have hGP_u₀ : IsGaussianProcess u₀ μ := hGP_coord.of_isGaussianProcess fun x ↦ by
    let J : Finset (Bool × Vec3) := {(false, x), (true, x)}
    let L : (J → ℝ) →L[ℝ] ℂ :=
      { toFun := fun f ↦ s2 * ((f ⟨(false, x), by simp [J]⟩ : ℂ) +
          Complex.I * (f ⟨(true, x), by simp [J]⟩ : ℂ))
        map_add' := fun f g ↦ by simp; ring
        map_smul' := fun r f ↦ by simp [Algebra.smul_def]; ring
        cont := continuous_const.mul <|
          (Complex.continuous_ofReal.comp (continuous_apply _)).add
            (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply _))) }
    exact ⟨J, L, fun _ ↦ rfl⟩
  obtain ⟨hmean_u₀, hpseudo_u₀, hcov_u₀⟩ := circular_pair_moments
    (X := fun x (ω : Ω) ↦ ω (false, x)) (Y := fun x (ω : Ω) ↦ ω (true, x))
    (fun x ↦ (hGP_coord.hasGaussianLaw_eval (false, x)).integrable)
    (fun x ↦ (hGP_coord.hasGaussianLaw_eval (true, x)).integrable)
    (fun x ↦ (hGP_coord.hasGaussianLaw_eval (false, x)).memLp_two)
    (fun x ↦ (hGP_coord.hasGaussianLaw_eval (true, x)).memLp_two)
    (fun x ↦ hmean_coord (false, x)) (fun x ↦ hmean_coord (true, x)) (N₀ := N₀)
    (fun x y ↦ by simpa [K', N₀] using hcov_coord (false, x) (false, y))
    (fun x y ↦ by simpa [K', N₀] using hcov_coord (true, x) (true, y))
    (fun x y ↦ by simpa [K'] using hcov_coord (false, x) (true, y))
    (fun x y ↦ by simpa [K'] using hcov_coord (true, x) (false, y))
  refine ⟨Ω, inferInstance, μ, u₀, ⟨hGP_u₀, hmean_u₀, hpseudo_u₀, hcov_u₀, fun _ ↦
    Real.exp_nonneg _⟩, by simp [N₀], fun _ ↦ Real.exp_pos _, integrable_gaussian_vec3,
    fun m ↦ ⟨4 ^ m * (m.factorial : ℝ) + 1, by positivity, fun z ↦
      (gaussian_vec3_rapid_decay m z).trans (by linarith)⟩, fun a ↦ ?_⟩
  let T : Ω ≃ᵐ Ω :=
    { toFun := fun ω p ↦ ω (p.1, p.2 + a), invFun := fun ω p ↦ ω (p.1, p.2 - a)
      left_inv := fun ω ↦ by ext ⟨b, x⟩; simp
      right_inv := fun ω ↦ by ext ⟨b, x⟩; simp
      measurable_toFun := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, p.2 + a)
      measurable_invFun := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, p.2 - a) }
  obtain ⟨_, hmap⟩ := map_eq_gaussianProcessLaw_of_isGaussianProcess (m := 0) (K := K')
    (X := fun (p : Bool × Vec3) (ω : Ω) ↦ ω (p.1, p.2 + a))
    (fun p ↦ measurable_pi_apply (p.1, p.2 + a))
    (hGP_coord.comp_right fun p : Bool × Vec3 ↦ (p.1, p.2 + a))
    (fun p ↦ hmean_coord (p.1, p.2 + a)) fun p q ↦ by
      rw [covariance_eval_gaussianProcessLaw 0 K' hK' (p.1, p.2 + a) (q.1, q.2 + a)]
      simp [K', add_sub_add_right_eq_sub]
  exact ⟨T, ⟨T.measurable, hmap⟩, fun _ _ ↦ rfl⟩

end Witnesses

end Papers.arxiv_2605_02540
