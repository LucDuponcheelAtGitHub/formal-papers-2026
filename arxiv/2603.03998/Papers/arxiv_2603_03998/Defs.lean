module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishnan Suresh, "Spectrally Corrected
   Polynomial Approximation for Quantum Singular Value Transformation", arXiv:2603.03998 (v2),
   https://arxiv.org/abs/2603.03998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianSpectralCount
public import PaperLib.LinearAlgebra.QuantumInformation.BlockEncoding
public import PaperLib.NumericalAnalysis.Approximation.LeastSquares
public import PaperLib.NumericalAnalysis.Approximation.OddChebyshevEquioscillation
public import PaperLib.NumericalAnalysis.LinearAlgebra.WeightedMinNorm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Definitions for Spectrally Corrected QSVT Polynomial Approximation

Core definitions and definitional/`@[simp]` API lemmas for arXiv:2603.03998v2, stated on
canonical `PaperLib` and `Mathlib` carriers inside `Papers.arxiv_2603_03998`.

## Main declarations

- **Block encoding & QSVT polynomial criteria (`sec:block_enc`, `sec:polyapprox`, `sec:mang`)**:
  `QSVTBlockEncoding`, `IsQSVTPolyBounded`, `IsQSVTPolyAccurate`, `IsQSVTPoly`,
  `polySubnormFactor`, `polySubnormFactorFull`, `normalizePoly`, `mangBasis`.
- **Pure spectral & spectrally corrected polynomials (`sec:spectralpoly`, `sec:correction`)**:
  `HasDiscreteAccuracy`, `pureSpectralCoeff`, `pureSpectralPoly`, `spectralResidual`,
  `spectralBasisMatrix`, `spectralGramMatrix`, `spectralMultipliers`, `spectralMultipliersPinv`,
  `spectralCorrCoeff`, `spectralCorrCoeffPinv`, `spectralCorrPoly`, `spectralCorrPolyPinv`,
  `spectralCorrectedPoly`, `spectralCorrectedPolyPinv`, `chebyshevOddVec`.
- **Degeneracy removal (`sec:degeneracy`)**:
  `mergeNodeList`, `mergeNodesCount`, `mergeNodes`, `dedupNodesCount`, `dedupNodes`.
- **QSVT evaluation metrics & spectral extension (`sec:experiments`, `sec:future`)**:
  `qsvtPolyVec`, `qsvtPostSelectProb`, `qsvtPostSelectProbLit`, `classicalUnitSol`, `qsvtUnitSol`,
  `qsvtFidelity`, `classicalCompliance`, `qsvtCompliance`, `maxEigResidual`, `spectralExtMatrix`,
  `spectralExtCoeff`, `spectralExtPoly`.

## Source correspondence

- `main.tex` (`arXiv:2603.03998v2`):
  - `sec:block_enc`: `QSVTBlockEncoding`.
  - `sec:polyapprox`, `sec:mang` (`eq:tauDefinition`, `eq:psucc`, `eq:approx_goal`,
    `eq:chebApproximation`, `eq:mang_ls`): `IsQSVTPolyBounded`, `IsQSVTPolyAccurate`,
    `IsQSVTPoly`, `polySubnormFactor`, `polySubnormFactorFull`, `normalizePoly`, `mangBasis`,
    `qsvtPostSelectProb`, `qsvtPostSelectProbLit`.
  - `sec:spectralpoly` (`eq:discrete_goal`, `eq:interpolation_system`, `eq:minnorm`):
    `HasDiscreteAccuracy`, `pureSpectralCoeff`, `pureSpectralPoly`.
  - `sec:correction` (Steps 1–4, `eq:gram`, `prop:bound`): `spectralResidual`,
    `spectralBasisMatrix`, `spectralGramMatrix`, `spectralMultipliers`, `spectralCorrCoeff`,
    `spectralCorrPoly`, `spectralCorrectedPoly`, `chebyshevOddVec`.
  - `sec:degeneracy` (`eq:merge`): `mergeNodeList`, `mergeNodesCount`, `mergeNodes`,
    `dedupNodesCount`, `dedupNodes`.
  - `sec:experiments` (`eq:fidelity`, `eq:compliance_qsvt`, §5.4.2): `classicalUnitSol`,
    `qsvtUnitSol`, `qsvtFidelity`, `classicalCompliance`, `qsvtCompliance`, `maxEigResidual`.
  - `sec:future` (§6.4): `spectralExtMatrix`, `spectralExtCoeff`, `spectralExtPoly`.
-/

public section

namespace Papers.arxiv_2603_03998

open scoped InnerProductSpace Matrix Polynomial RealInnerProductSpace

/-! ### 1. Block Encoding and QSVT Polynomial Criteria -/

section BlockEncodingAndPoly

/-- A quantum unitary block encoding of a real `N × N` matrix `A` using `a` ancilla qubits
(dimension `2 ^ a`), placing `α⁻¹ • A` in the `|0^a⟩`-conditioned top-left block. -/
def QSVTBlockEncoding {N : ℕ} (a : ℕ) (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) : Prop :=
  QuantumInformation.IsRealUnitaryBlockEncoding U (0 : Fin (2 ^ a)) A α

/-- Definitional expansion of `QSVTBlockEncoding`. -/
theorem qsvtBlockEncoding_def {N : ℕ} (a : ℕ)
    (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    QSVTBlockEncoding a U A α =
      QuantumInformation.IsRealUnitaryBlockEncoding U (0 : Fin (2 ^ a)) A α := by
  rfl

/-- Unfolding characterization of `QSVTBlockEncoding`. -/
@[simp, grind =]
theorem qsvtBlockEncoding_iff {N : ℕ} (a : ℕ)
    (U : Matrix (Fin (2 ^ a) × Fin N) (Fin (2 ^ a) × Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℝ) (α : ℝ) :
    QSVTBlockEncoding a U A α ↔
      QuantumInformation.IsRealUnitaryBlockEncoding U (0 : Fin (2 ^ a)) A α := by
  rfl

/-- QSVT boundedness requirement on `[-1, 1]`: `|p(x)| ≤ 1` for every `x ∈ [-1, 1]`. -/
def IsQSVTPolyBounded (p : ℝ[X]) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1

/-- Definitional expansion of `IsQSVTPolyBounded`. -/
theorem isQSVTPolyBounded_def (p : ℝ[X]) :
    IsQSVTPolyBounded p = (∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1) := by
  rfl

/-- Unfolding characterization of `IsQSVTPolyBounded`. -/
@[simp, grind =]
theorem isQSVTPolyBounded_iff (p : ℝ[X]) :
    IsQSVTPolyBounded p ↔ ∀ x ∈ Set.Icc (-1 : ℝ) 1, |p.eval x| ≤ 1 := by
  rfl

/-- Continuous inverse-approximation accuracy requirement on `[a, 1]`:
`|x * p(x) - 1| ≤ ε` for every `x ∈ [a, 1]`. -/
def IsQSVTPolyAccurate (a ε : ℝ) (p : ℝ[X]) : Prop :=
  ∀ x ∈ Set.Icc a 1, |x * p.eval x - 1| ≤ ε

/-- Definitional expansion of `IsQSVTPolyAccurate`. -/
theorem isQSVTPolyAccurate_def (a ε : ℝ) (p : ℝ[X]) :
    IsQSVTPolyAccurate a ε p = (∀ x ∈ Set.Icc a 1, |x * p.eval x - 1| ≤ ε) := by
  rfl

/-- Unfolding characterization of `IsQSVTPolyAccurate`. -/
@[simp, grind =]
theorem isQSVTPolyAccurate_iff (a ε : ℝ) (p : ℝ[X]) :
    IsQSVTPolyAccurate a ε p ↔ ∀ x ∈ Set.Icc a 1, |x * p.eval x - 1| ≤ ε := by
  rfl

/-- Combined QSVT polynomial specification: odd parity, `|p(x)| ≤ 1` on `[-1, 1]`, and
`|x * p(x) - 1| ≤ ε` on `[a, 1]`. -/
def IsQSVTPoly (a ε : ℝ) (p : ℝ[X]) : Prop :=
  Polynomial.IsOddPoly p ∧ IsQSVTPolyBounded p ∧ IsQSVTPolyAccurate a ε p

/-- Definitional expansion of `IsQSVTPoly`. -/
theorem isQSVTPoly_def (a ε : ℝ) (p : ℝ[X]) :
    IsQSVTPoly a ε p =
      (Polynomial.IsOddPoly p ∧ IsQSVTPolyBounded p ∧ IsQSVTPolyAccurate a ε p) := by
  rfl

/-- Unfolding characterization of `IsQSVTPoly`. -/
@[simp, grind =]
theorem isQSVTPoly_iff (a ε : ℝ) (p : ℝ[X]) :
    IsQSVTPoly a ε p ↔
      Polynomial.IsOddPoly p ∧ IsQSVTPolyBounded p ∧ IsQSVTPolyAccurate a ε p := by
  rfl

/-- Polynomial subnormalization factor `τ = sup_{x ∈ [-1, -a] ∪ [a, 1]} |p(x)|` over the two-sided
spectral band `[-1, -a] ∪ [a, 1]`. -/
noncomputable def polySubnormFactor (a : ℝ) (p : ℝ[X]) : ℝ :=
  sSup ((fun x ↦ |p.eval x|) '' (Set.Icc (-1 : ℝ) (-a) ∪ Set.Icc a 1))

/-- Definitional formula for `polySubnormFactor`. -/
theorem polySubnormFactor_def (a : ℝ) (p : ℝ[X]) :
    polySubnormFactor a p =
      sSup ((fun x ↦ |p.eval x|) '' (Set.Icc (-1 : ℝ) (-a) ∪ Set.Icc a 1)) := by
  rfl

/-- Repaired polynomial subnormalization factor `τ = sup_{x ∈ [-1, 1]} |p(x)|` over the full
interval `[-1, 1]`. -/
noncomputable def polySubnormFactorFull (p : ℝ[X]) : ℝ :=
  sSup ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional formula for `polySubnormFactorFull`. -/
theorem polySubnormFactorFull_def (p : ℝ[X]) :
    polySubnormFactorFull p = sSup ((fun x ↦ |p.eval x|) '' Set.Icc (-1 : ℝ) 1) := by
  rfl

/-- Normalized polynomial `p(x) = τ⁻¹ * pHat(x)`. -/
noncomputable def normalizePoly (τ : ℝ) (pHat : ℝ[X]) : ℝ[X] :=
  τ⁻¹ • pHat

/-- Definitional formula for `normalizePoly`. -/
theorem normalizePoly_def (τ : ℝ) (pHat : ℝ[X]) :
    normalizePoly τ pHat = τ⁻¹ • pHat := by
  rfl

/-- Pointwise evaluation of `normalizePoly`. -/
@[simp, grind =]
theorem normalizePoly_eval (τ : ℝ) (pHat : ℝ[X]) (x : ℝ) :
    (normalizePoly τ pHat).eval x = τ⁻¹ * pHat.eval x := by
  simp [normalizePoly]

/-- Weighted cosine basis `θ ↦ cos θ * T_{2j+1}(cos θ)` on `[0, arccos a]` for the trigonometric
`L²` least-squares polynomial approximation. -/
noncomputable def mangBasis (n : ℕ) (j : Fin n) (θ : ℝ) : ℝ :=
  Real.cos θ * (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (Real.cos θ)

/-- Definitional formula for `mangBasis`. -/
theorem mangBasis_def (n : ℕ) (j : Fin n) (θ : ℝ) :
    mangBasis n j θ =
      Real.cos θ * (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (Real.cos θ) := by
  rfl

/-- Pointwise evaluation of `mangBasis`. -/
@[simp, grind =]
theorem mangBasis_apply (n : ℕ) (j : Fin n) (θ : ℝ) :
    mangBasis n j θ =
      Real.cos θ * (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (Real.cos θ) := by
  rfl

end BlockEncodingAndPoly

/-! ### 2. Pure Spectral and Spectrally Corrected Polynomials -/

section SpectralAndCorrected

/-- Discrete accuracy criterion on eigenvalue nodes `lam : Fin K → ℝ`:
`|lam k * p(lam k) - 1| ≤ ε` for every `k : Fin K`. -/
def HasDiscreteAccuracy {K : ℕ} (lam : Fin K → ℝ) (ε : ℝ) (p : ℝ[X]) : Prop :=
  ∀ k : Fin K, |lam k * p.eval (lam k) - 1| ≤ ε

/-- Definitional expansion of `HasDiscreteAccuracy`. -/
theorem hasDiscreteAccuracy_def {K : ℕ} (lam : Fin K → ℝ) (ε : ℝ) (p : ℝ[X]) :
    HasDiscreteAccuracy lam ε p = ∀ k : Fin K, |lam k * p.eval (lam k) - 1| ≤ ε := by
  rfl

/-- Unfolding characterization of `HasDiscreteAccuracy`. -/
@[simp, grind =]
theorem hasDiscreteAccuracy_iff {K : ℕ} (lam : Fin K → ℝ) (ε : ℝ) (p : ℝ[X]) :
    HasDiscreteAccuracy lam ε p ↔ ∀ k : Fin K, |lam k * p.eval (lam k) - 1| ≤ ε := by
  rfl

/-- Weighted odd Chebyshev constraint matrix `Λ_K B_K` with entries `lam k * T_{2j+1}(lam k)`. -/
noncomputable def spectralBasisMatrix {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) :
    Matrix (Fin K) (Fin n₀) ℝ :=
  Polynomial.oddWeightedChebyshevMatrix lam n₀

/-- Definitional formula for `spectralBasisMatrix`. -/
theorem spectralBasisMatrix_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) :
    spectralBasisMatrix lam n₀ = Polynomial.oddWeightedChebyshevMatrix lam n₀ := by
  rfl

/-- Entry formula for `spectralBasisMatrix`. -/
@[simp, grind =]
theorem spectralBasisMatrix_apply {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (k : Fin K)
    (j : Fin n₀) :
    spectralBasisMatrix lam n₀ k j =
      lam k * (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval (lam k) := by
  simp [spectralBasisMatrix, Polynomial.oddWeightedChebyshevMatrix_apply]

/-- Minimum-norm Chebyshev coefficients `c* = (Λ B)⁺ 1` via the Moore–Penrose pseudoinverse of
`spectralBasisMatrix lam n`. -/
noncomputable def pureSpectralCoeff {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) : Fin n → ℝ :=
  (spectralBasisMatrix lam n).pinv *ᵥ (fun _ ↦ 1)

/-- Definitional formula for `pureSpectralCoeff`. -/
theorem pureSpectralCoeff_def {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) :
    pureSpectralCoeff lam n = (spectralBasisMatrix lam n).pinv *ᵥ (fun _ ↦ 1) := by
  rfl

/-- The pure spectral polynomial `p_S(x) = ∑ j, c*_j T_{2j+1}(x)`. -/
noncomputable def pureSpectralPoly {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) : ℝ[X] :=
  Polynomial.oddChebyshevExpand (pureSpectralCoeff lam n)

/-- Definitional formula for `pureSpectralPoly`. -/
theorem pureSpectralPoly_def {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) :
    pureSpectralPoly lam n = Polynomial.oddChebyshevExpand (pureSpectralCoeff lam n) := by
  rfl

/-- Pointwise evaluation of `pureSpectralPoly`. -/
@[simp, grind =]
theorem pureSpectralPoly_eval {N : ℕ} (lam : Fin N → ℝ) (n : ℕ) (x : ℝ) :
    (pureSpectralPoly lam n).eval x =
      ∑ j : Fin n, pureSpectralCoeff lam n j *
        (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x := by
  simp [pureSpectralPoly, Polynomial.eval_oddChebyshevExpand]

/-- Spectral residual vector `r_k = 1 - lam k * p₀(lam k)` of a base polynomial `p₀` at `lam`. -/
noncomputable def spectralResidual {K : ℕ} (lam : Fin K → ℝ) (p₀ : ℝ[X]) : Fin K → ℝ :=
  fun k ↦ 1 - lam k * p₀.eval (lam k)

/-- Definitional formula for `spectralResidual`. -/
theorem spectralResidual_def {K : ℕ} (lam : Fin K → ℝ) (p₀ : ℝ[X]) :
    spectralResidual lam p₀ = fun k ↦ 1 - lam k * p₀.eval (lam k) := by
  rfl

/-- Coordinate evaluation of `spectralResidual`. -/
@[simp, grind =]
theorem spectralResidual_apply {K : ℕ} (lam : Fin K → ℝ) (p₀ : ℝ[X]) (k : Fin K) :
    spectralResidual lam p₀ k = 1 - lam k * p₀.eval (lam k) := by
  rfl

/-- Spectral Gram matrix `G = (Λ_K B_K) (Λ_K B_K)ᵀ` of the weighted odd Chebyshev constraints. -/
noncomputable def spectralGramMatrix {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  spectralBasisMatrix lam n₀ * (spectralBasisMatrix lam n₀)ᵀ

/-- Definitional formula for `spectralGramMatrix`. -/
theorem spectralGramMatrix_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) :
    spectralGramMatrix lam n₀ = spectralBasisMatrix lam n₀ * (spectralBasisMatrix lam n₀)ᵀ := by
  rfl

/-- Dual multiplier vector `α = G⁻¹ r` via the nonsingular inverse of `spectralGramMatrix`. -/
noncomputable def spectralMultipliers {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    Fin K → ℝ :=
  (spectralGramMatrix lam n₀)⁻¹ *ᵥ spectralResidual lam p₀

/-- Definitional formula for `spectralMultipliers`. -/
theorem spectralMultipliers_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralMultipliers lam n₀ p₀ =
      (spectralGramMatrix lam n₀)⁻¹ *ᵥ spectralResidual lam p₀ := by
  rfl

/-- Dual multiplier vector `α = G⁺ r` via the Moore–Penrose pseudoinverse, valid even when
eigenvalues coincide and `G` is singular. -/
noncomputable def spectralMultipliersPinv {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    Fin K → ℝ :=
  (spectralGramMatrix lam n₀).pinv *ᵥ spectralResidual lam p₀

/-- Definitional formula for `spectralMultipliersPinv`. -/
theorem spectralMultipliersPinv_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralMultipliersPinv lam n₀ p₀ =
      (spectralGramMatrix lam n₀).pinv *ᵥ spectralResidual lam p₀ := by
  rfl

/-- Chebyshev correction coefficients `c^{corr} = (Λ_K B_K)ᵀ α` via nonsingular Gram solve. -/
noncomputable def spectralCorrCoeff {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    Fin n₀ → ℝ :=
  (spectralBasisMatrix lam n₀)ᵀ *ᵥ spectralMultipliers lam n₀ p₀

/-- Definitional formula for `spectralCorrCoeff`. -/
theorem spectralCorrCoeff_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrCoeff lam n₀ p₀ =
      (spectralBasisMatrix lam n₀)ᵀ *ᵥ spectralMultipliers lam n₀ p₀ := by
  rfl

/-- Chebyshev correction coefficients via Moore–Penrose pseudoinverse minimum-norm solve. -/
noncomputable def spectralCorrCoeffPinv {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    Fin n₀ → ℝ :=
  Matrix.weightedMinNormSolPinv (1 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (spectralBasisMatrix lam n₀) (spectralResidual lam p₀)

/-- Definitional formula for `spectralCorrCoeffPinv`. -/
theorem spectralCorrCoeffPinv_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrCoeffPinv lam n₀ p₀ =
      Matrix.weightedMinNormSolPinv (1 : Matrix (Fin n₀) (Fin n₀) ℝ)
        (spectralBasisMatrix lam n₀) (spectralResidual lam p₀) := by
  rfl

/-- Spectral correction polynomial `p_{corr}(x) = ∑ j, c^{corr}_j T_{2j+1}(x)`. -/
noncomputable def spectralCorrPoly {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) : ℝ[X] :=
  Polynomial.oddChebyshevExpand (spectralCorrCoeff lam n₀ p₀)

/-- Definitional formula for `spectralCorrPoly`. -/
theorem spectralCorrPoly_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrPoly lam n₀ p₀ =
      Polynomial.oddChebyshevExpand (spectralCorrCoeff lam n₀ p₀) := by
  rfl

/-- Pointwise evaluation of `spectralCorrPoly`. -/
@[simp, grind =]
theorem spectralCorrPoly_eval {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) (x : ℝ) :
    (spectralCorrPoly lam n₀ p₀).eval x =
      ∑ j : Fin n₀, spectralCorrCoeff lam n₀ p₀ j *
        (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x := by
  simp [spectralCorrPoly, Polynomial.eval_oddChebyshevExpand]

/-- Spectral correction polynomial using the Moore–Penrose pseudoinverse solve. -/
noncomputable def spectralCorrPolyPinv {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    ℝ[X] :=
  Polynomial.oddChebyshevExpand (spectralCorrCoeffPinv lam n₀ p₀)

/-- Definitional formula for `spectralCorrPolyPinv`. -/
theorem spectralCorrPolyPinv_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrPolyPinv lam n₀ p₀ =
      Polynomial.oddChebyshevExpand (spectralCorrCoeffPinv lam n₀ p₀) := by
  rfl

/-- Pointwise evaluation of `spectralCorrPolyPinv`. -/
@[simp, grind =]
theorem spectralCorrPolyPinv_eval {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) (x : ℝ) :
    (spectralCorrPolyPinv lam n₀ p₀).eval x =
      ∑ j : Fin n₀, spectralCorrCoeffPinv lam n₀ p₀ j *
        (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x := by
  simp [spectralCorrPolyPinv, Polynomial.eval_oddChebyshevExpand]

/-- Spectrally corrected polynomial `p_{SC} = p₀ + p_{corr}`. -/
noncomputable def spectralCorrectedPoly {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    ℝ[X] :=
  p₀ + spectralCorrPoly lam n₀ p₀

/-- Definitional formula for `spectralCorrectedPoly`. -/
theorem spectralCorrectedPoly_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrectedPoly lam n₀ p₀ = p₀ + spectralCorrPoly lam n₀ p₀ := by
  rfl

/-- Pointwise evaluation of `spectralCorrectedPoly`. -/
@[simp, grind =]
theorem spectralCorrectedPoly_eval {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) (x : ℝ) :
    (spectralCorrectedPoly lam n₀ p₀).eval x =
      p₀.eval x + (spectralCorrPoly lam n₀ p₀).eval x := by
  simp [spectralCorrectedPoly]

/-- Spectrally corrected polynomial using the Moore–Penrose pseudoinverse correction. -/
noncomputable def spectralCorrectedPolyPinv {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    ℝ[X] :=
  p₀ + spectralCorrPolyPinv lam n₀ p₀

/-- Definitional formula for `spectralCorrectedPolyPinv`. -/
theorem spectralCorrectedPolyPinv_def {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X]) :
    spectralCorrectedPolyPinv lam n₀ p₀ = p₀ + spectralCorrPolyPinv lam n₀ p₀ := by
  rfl

/-- Pointwise evaluation of `spectralCorrectedPolyPinv`. -/
@[simp, grind =]
theorem spectralCorrectedPolyPinv_eval {K : ℕ} (lam : Fin K → ℝ) (n₀ : ℕ) (p₀ : ℝ[X])
    (x : ℝ) :
    (spectralCorrectedPolyPinv lam n₀ p₀).eval x =
      p₀.eval x + (spectralCorrPolyPinv lam n₀ p₀).eval x := by
  simp [spectralCorrectedPolyPinv]

/-- Odd Chebyshev evaluation vector `T(x) = (T₁(x), T₃(x), …, T_{2n₀-1}(x))`. -/
noncomputable def chebyshevOddVec (n₀ : ℕ) (x : ℝ) : Fin n₀ → ℝ :=
  fun j ↦ (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x

/-- Definitional formula for `chebyshevOddVec`. -/
theorem chebyshevOddVec_def (n₀ : ℕ) (x : ℝ) :
    chebyshevOddVec n₀ x = fun j ↦ (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x := by
  rfl

/-- Coordinate evaluation of `chebyshevOddVec`. -/
@[simp, grind =]
theorem chebyshevOddVec_apply (n₀ : ℕ) (x : ℝ) (j : Fin n₀) :
    chebyshevOddVec n₀ x j = (Polynomial.Chebyshev.T ℝ (2 * j.1 + 1 : ℕ)).eval x := by
  rfl

end SpectralAndCorrected

/-! ### 3. Degeneracy Removal and Tolerance Merging -/

section Degeneracy

/-- Accumulator-based greedy tolerance-merging filter on real lists: retains `x` iff no already
accepted representative `y ∈ acc` satisfies `x = y ∨ |x - y| < δ`. When `δ = 0`, this performs
exact deduplication. -/
noncomputable def mergeNodeList (δ : ℝ) (acc : List ℝ) : List ℝ → List ℝ
  | [] => acc
  | x :: xs =>
    @ite _ (∃ y ∈ acc, x = y ∨ |x - y| < δ) (Classical.propDecidable _)
      (mergeNodeList δ acc xs) (mergeNodeList δ (acc ++ [x]) xs)

/-- Effective constraint count `K_eff` after greedy tolerance merging (`x = y ∨ |x - y| < δ`). -/
noncomputable def mergeNodesCount {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) : ℕ :=
  (mergeNodeList δ [] (List.ofFn lam)).length

/-- Definitional formula for `mergeNodesCount`. -/
theorem mergeNodesCount_def {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) :
    mergeNodesCount δ lam = (mergeNodeList δ [] (List.ofFn lam)).length := by
  rfl

/-- Retained eigenvalue representatives after greedy tolerance merging. -/
noncomputable def mergeNodes {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) :
    Fin (mergeNodesCount δ lam) → ℝ :=
  fun j ↦ (mergeNodeList δ [] (List.ofFn lam))[j.1]'(by rw [← mergeNodesCount_def]; exact j.2)

/-- Coordinate evaluation of `mergeNodes`. -/
@[simp, grind =]
theorem mergeNodes_apply {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) (j : Fin (mergeNodesCount δ lam)) :
    mergeNodes δ lam j =
      (mergeNodeList δ [] (List.ofFn lam))[j.1]'(by rw [← mergeNodesCount_def]; exact j.2) := by
  rfl

/-- Effective constraint count `K_eff` after exact duplicate removal (`δ = 0`). -/
noncomputable def dedupNodesCount {K : ℕ} (lam : Fin K → ℝ) : ℕ :=
  mergeNodesCount 0 lam

/-- Definitional formula for `dedupNodesCount`. -/
theorem dedupNodesCount_def {K : ℕ} (lam : Fin K → ℝ) :
    dedupNodesCount lam = mergeNodesCount 0 lam := by
  rfl

/-- Reduced vector of exact distinct eigenvalue representatives `Fin (dedupNodesCount lam) → ℝ`. -/
noncomputable def dedupNodes {K : ℕ} (lam : Fin K → ℝ) : Fin (dedupNodesCount lam) → ℝ :=
  fun j ↦ mergeNodes 0 lam (j.cast (dedupNodesCount_def lam))

/-- Definitional formula for `dedupNodes`. -/
theorem dedupNodes_def {K : ℕ} (lam : Fin K → ℝ) :
    dedupNodes lam = fun j ↦ mergeNodes 0 lam (j.cast (dedupNodesCount_def lam)) := by
  rfl

private lemma mergeNodeList_mem_imp (δ : ℝ) (acc xs : List ℝ) {z : ℝ}
    (hz : z ∈ mergeNodeList δ acc xs) : z ∈ acc ∨ z ∈ xs := by
  induction xs generalizing acc with
  | nil => exact Or.inl hz
  | cons x xs ih =>
    dsimp [mergeNodeList] at hz
    split_ifs at hz with h
    · rcases ih acc hz with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (List.mem_cons_of_mem x h2)
    · rcases ih (acc ++ [x]) hz with h1 | h2
      · rcases List.mem_append.mp h1 with ha | hx
        · exact Or.inl ha
        · rw [List.mem_singleton] at hx
          exact Or.inr (hx ▸ List.mem_cons_self)
      · exact Or.inr (List.mem_cons_of_mem x h2)

private lemma mergeNodeList_acc_sub (δ : ℝ) (acc xs : List ℝ) {z : ℝ}
    (hz : z ∈ acc) : z ∈ mergeNodeList δ acc xs := by
  induction xs generalizing acc with
  | nil => exact hz
  | cons x xs ih =>
    dsimp [mergeNodeList]
    split_ifs
    · exact ih acc hz
    · exact ih (acc ++ [x]) (List.mem_append.mpr (Or.inl hz))

private lemma mergeNodeList_length_le (δ : ℝ) (acc xs : List ℝ) :
    (mergeNodeList δ acc xs).length ≤ acc.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [mergeNodeList]
  | cons x xs ih =>
    dsimp [mergeNodeList]
    split_ifs
    · exact (ih acc).trans (by simp)
    · exact (ih (acc ++ [x])).trans (by simp; omega)

private lemma mergeNodeList_covers (δ : ℝ) (acc xs : List ℝ)
    (hacc : ∀ x ∈ acc, ∃ y ∈ acc, x = y ∨ |x - y| < δ) {x : ℝ} (hx : x ∈ xs) :
    ∃ y ∈ mergeNodeList δ acc xs, x = y ∨ |x - y| < δ := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a xs ih =>
    dsimp [mergeNodeList]
    split_ifs with h
    · rcases List.mem_cons.mp hx with rfl | hmem
      · obtain ⟨y, hy, hxy⟩ := h
        exact ⟨y, mergeNodeList_acc_sub δ acc xs hy, hxy⟩
      · exact ih acc hacc hmem
    · have ha_mem : a ∈ acc ++ [a] :=
        List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
      have hacc' : ∀ z ∈ acc ++ [a], ∃ y ∈ acc ++ [a], z = y ∨ |z - y| < δ := by
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · obtain ⟨y, hy, hzy⟩ := hacc z hz1
          exact ⟨y, List.mem_append.mpr (Or.inl hy), hzy⟩
        · rw [List.mem_singleton] at hz2
          exact ⟨a, ha_mem, Or.inl hz2⟩
      rcases List.mem_cons.mp hx with heq | hmem
      · exact ⟨a, mergeNodeList_acc_sub δ (acc ++ [a]) xs ha_mem, Or.inl heq⟩
      · exact ih (acc ++ [a]) hacc' hmem

private lemma mergeNodeList_pairwise (δ : ℝ) (acc xs : List ℝ)
    (hacc : acc.Pairwise fun a b ↦ a ≠ b ∧ δ ≤ |a - b|) :
    (mergeNodeList δ acc xs).Pairwise fun a b ↦ a ≠ b ∧ δ ≤ |a - b| := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a xs ih =>
    dsimp [mergeNodeList]
    split_ifs with h
    · exact ih acc hacc
    · refine ih (acc ++ [a]) ?_
      rw [List.pairwise_append]
      refine ⟨hacc, List.pairwise_singleton _ _, fun y hy z hz ↦ ?_⟩
      rcases List.mem_singleton.mp hz with rfl
      have hne : y ≠ z := fun heq ↦ h ⟨y, hy, Or.inl heq.symm⟩
      have hle : δ ≤ |y - z| := by
        by_contra hlt
        push Not at hlt
        exact h ⟨y, hy, Or.inr (by simpa [abs_sub_comm] using hlt)⟩
      exact ⟨hne, hle⟩

/-- Effective constraint count after greedy `δ`-merging satisfies `K_eff ≤ K`. -/
theorem mergeNodesCount_le {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) :
    mergeNodesCount δ lam ≤ K := by
  simpa [mergeNodesCount_def, List.length_ofFn] using
    mergeNodeList_length_le δ [] (List.ofFn lam)

/-- Every retained representative of `mergeNodes δ lam` is one of the input nodes `lam k`. -/
theorem mem_range_mergeNodes_imp {K : ℕ} {δ : ℝ} {lam : Fin K → ℝ} {x : ℝ}
    (hx : x ∈ Set.range (mergeNodes δ lam)) : x ∈ Set.range lam := by
  rcases hx with ⟨j, rfl⟩
  rw [mergeNodes_apply]
  have hmem : (mergeNodeList δ [] (List.ofFn lam))[j.1]'(by rw [← mergeNodesCount_def]; exact j.2) ∈
      mergeNodeList δ [] (List.ofFn lam) := List.getElem_mem _
  rcases mergeNodeList_mem_imp δ [] (List.ofFn lam) hmem with hnil | hin
  · cases hnil
  · rwa [List.mem_ofFn] at hin

/-- For `δ > 0`, every input node `lam k` lies within distance `< δ` of a retained representative
`mergeNodes δ lam j`. -/
theorem exists_mergeNodes_abs_sub_lt {K : ℕ} {δ : ℝ} (hδ : 0 < δ) (lam : Fin K → ℝ)
    (k : Fin K) :
    ∃ j : Fin (mergeNodesCount δ lam), |lam k - mergeNodes δ lam j| < δ := by
  have hk : lam k ∈ List.ofFn lam := List.mem_ofFn.mpr ⟨k, rfl⟩
  obtain ⟨y, hy, hxy⟩ :=
    mergeNodeList_covers δ [] (List.ofFn lam) (fun _ h ↦ by cases h) hk
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hy
  refine ⟨⟨idx, by rwa [mergeNodesCount_def]⟩, ?_⟩
  have hsub : mergeNodes δ lam ⟨idx, by rwa [mergeNodesCount_def]⟩ = y := by
    rw [mergeNodes_apply]
    exact hval
  rw [hsub]
  rcases hxy with rfl | hlt
  · simpa [sub_self, abs_zero] using hδ
  · exact hlt

/-- Distinct indices of `mergeNodes δ lam` carry distinct values separated by at least `δ`. -/
theorem mergeNodes_pairwise_sep {K : ℕ} {δ : ℝ} (lam : Fin K → ℝ)
    {i j : Fin (mergeNodesCount δ lam)} (hij : i ≠ j) :
    mergeNodes δ lam i ≠ mergeNodes δ lam j ∧ δ ≤ |mergeNodes δ lam i - mergeNodes δ lam j| := by
  have hpw := mergeNodeList_pairwise δ [] (List.ofFn lam) List.Pairwise.nil
  simp only [mergeNodes_apply]
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hpw i.1 j.1
      (by rw [← mergeNodesCount_def]; exact i.2) (by rw [← mergeNodesCount_def]; exact j.2) hlt
  · have h := List.pairwise_iff_getElem.mp hpw j.1 i.1
      (by rw [← mergeNodesCount_def]; exact j.2) (by rw [← mergeNodesCount_def]; exact i.2) hgt
    exact ⟨h.1.symm, by simpa [abs_sub_comm] using h.2⟩

/-- `mergeNodes δ lam` is injective for every `δ : ℝ`. -/
theorem mergeNodes_injective {K : ℕ} (δ : ℝ) (lam : Fin K → ℝ) :
    Function.Injective (mergeNodes δ lam) := by
  intro i j hij
  by_contra hne
  exact (mergeNodes_pairwise_sep lam hne).1 hij

/-- Exact cardinality bound `dedupNodesCount lam ≤ K`. -/
theorem dedupNodesCount_le {K : ℕ} (lam : Fin K → ℝ) : dedupNodesCount lam ≤ K :=
  mergeNodesCount_le 0 lam

/-- `dedupNodes lam` is injective. -/
theorem dedupNodes_injective {K : ℕ} (lam : Fin K → ℝ) :
    Function.Injective (dedupNodes lam) := by
  intro i j hij
  have hcast := mergeNodes_injective 0 lam hij
  exact Fin.ext (by simpa using congrArg Fin.val hcast)

/-- Exact equality between the sets of values of `dedupNodes lam` and `lam`. -/
theorem mem_range_dedupNodes_iff {K : ℕ} (lam : Fin K → ℝ) (x : ℝ) :
    x ∈ Set.range (dedupNodes lam) ↔ x ∈ Set.range lam := by
  constructor
  · rintro ⟨j, rfl⟩
    exact mem_range_mergeNodes_imp ⟨j.cast (dedupNodesCount_def lam), rfl⟩
  · rintro ⟨k, rfl⟩
    have hk : lam k ∈ List.ofFn lam := List.mem_ofFn.mpr ⟨k, rfl⟩
    obtain ⟨y, hy, hxy⟩ :=
      mergeNodeList_covers 0 [] (List.ofFn lam) (fun _ h ↦ by cases h) hk
    have heq : lam k = y := by
      rcases hxy with rfl | hlt
      · rfl
      · exfalso; linarith [abs_nonneg (lam k - y)]
    obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hy
    refine ⟨⟨idx, by rw [dedupNodesCount_def, mergeNodesCount_def]; exact hidx⟩, ?_⟩
    rw [dedupNodes_def]
    dsimp only
    rw [mergeNodes_apply]
    exact hval.trans heq.symm

/-- The exact deduplicated representative count equals `(Finset.univ.image lam).card`. -/
theorem dedupNodesCount_eq_card_image {K : ℕ} (lam : Fin K → ℝ) :
    dedupNodesCount lam = (Finset.univ.image lam).card := by
  have himg : Finset.univ.image (dedupNodes lam) = Finset.univ.image lam := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    simpa [Set.mem_range] using mem_range_dedupNodes_iff lam x
  rw [← himg, Finset.card_image_of_injective _ (dedupNodes_injective lam), Finset.card_fin]

/-- If every pair of distinct values in `Set.range lam` is separated by at least `δ > 0`,
then greedy merging retains all distinct values (`Set.range (mergeNodes δ lam) = Set.range lam`).
-/
theorem mem_range_mergeNodes_iff_of_sep {K : ℕ} {δ : ℝ} (hδ : 0 < δ) {lam : Fin K → ℝ}
    (hsep : ∀ i j, lam i ≠ lam j → δ ≤ |lam i - lam j|) (x : ℝ) :
    x ∈ Set.range (mergeNodes δ lam) ↔ x ∈ Set.range lam := by
  refine ⟨fun hx ↦ mem_range_mergeNodes_imp hx, ?_⟩
  rintro ⟨k, rfl⟩
  obtain ⟨j, hj⟩ := exists_mergeNodes_abs_sub_lt hδ lam k
  obtain ⟨i, hi⟩ := mem_range_mergeNodes_imp ⟨j, rfl⟩
  have hEq : lam k = mergeNodes δ lam j := by
    by_contra hne
    have h1 := hsep k i (hi.symm ▸ hne)
    rw [hi] at h1
    linarith
  exact ⟨j, hEq.symm⟩

end Degeneracy

/-! ### 4. QSVT Evaluation Metrics and Spectral Extension -/

section MetricsAndExtension

/-- Real Euclidean vector `p(A) *ᵥ b` arising from evaluating `p : ℝ[X]` on `A`. -/
noncomputable def qsvtPolyVec {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) : n → ℝ :=
  Polynomial.aeval A p *ᵥ b

/-- Definitional formula for `qsvtPolyVec`. -/
theorem qsvtPolyVec_def {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPolyVec p A b = Polynomial.aeval A p *ᵥ b := by
  rfl

/-- Post-selection success probability `‖p(A)b‖²` of the normalized QSVT polynomial `p = pHat / τ`.
-/
noncomputable def qsvtPostSelectProb {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (qsvtPolyVec p A b)‖ ^ 2

/-- Definitional formula for `qsvtPostSelectProb`. -/
theorem qsvtPostSelectProb_def {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPostSelectProb p A b = ‖WithLp.toLp 2 (qsvtPolyVec p A b)‖ ^ 2 := by
  rfl

/-- Twice-normalized post-selection expression `‖p(A)b‖² / τ²`, which divides by `τ` a second
time when `p` is already normalized as `pHat / τ`. -/
noncomputable def qsvtPostSelectProbLit {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 (qsvtPolyVec p A b)‖ ^ 2 / τ ^ 2

/-- Definitional formula for `qsvtPostSelectProbLit`. -/
theorem qsvtPostSelectProbLit_def {n : Type*} [Fintype n] [DecidableEq n]
    (τ : ℝ) (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtPostSelectProbLit τ p A b = ‖WithLp.toLp 2 (qsvtPolyVec p A b)‖ ^ 2 / τ ^ 2 := by
  rfl

/-- Normalized classical solution vector `u = A⁻¹ b / ‖A⁻¹ b‖` in `EuclideanSpace ℝ n`. -/
noncomputable def classicalUnitSol {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) : EuclideanSpace ℝ n :=
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (A⁻¹ *ᵥ b)
  ‖v‖⁻¹ • v

/-- Definitional formula for `classicalUnitSol`. -/
theorem classicalUnitSol_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    classicalUnitSol A b =
      (‖WithLp.toLp 2 (A⁻¹ *ᵥ b)‖⁻¹ : ℝ) • WithLp.toLp 2 (A⁻¹ *ᵥ b) := by
  rfl

/-- Normalized QSVT output state `u_{QSVT} = p(A) b / ‖p(A) b‖` in `EuclideanSpace ℝ n`. -/
noncomputable def qsvtUnitSol {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) : EuclideanSpace ℝ n :=
  let v : EuclideanSpace ℝ n := WithLp.toLp 2 (qsvtPolyVec p A b)
  ‖v‖⁻¹ • v

/-- Definitional formula for `qsvtUnitSol`. -/
theorem qsvtUnitSol_def {n : Type*} [Fintype n] [DecidableEq n]
    (p : ℝ[X]) (A : Matrix n n ℝ) (b : n → ℝ) :
    qsvtUnitSol p A b =
      (‖WithLp.toLp 2 (qsvtPolyVec p A b)‖⁻¹ : ℝ) • WithLp.toLp 2 (qsvtPolyVec p A b) := by
  rfl

/-- QSVT output state fidelity `F = |uᵀ u_{QSVT}|²`. -/
noncomputable def qsvtFidelity {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p : ℝ[X]) : ℝ :=
  ⟪classicalUnitSol A b, qsvtUnitSol p A b⟫_ℝ ^ 2

/-- Definitional formula for `qsvtFidelity`. -/
theorem qsvtFidelity_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) (p : ℝ[X]) :
    qsvtFidelity A b p = ⟪classicalUnitSol A b, qsvtUnitSol p A b⟫_ℝ ^ 2 := by
  rfl

/-- Classical compliance `C = bᵀ A⁻¹ b`. -/
noncomputable def classicalCompliance {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) : ℝ :=
  dotProduct b (A⁻¹ *ᵥ b)

/-- Definitional formula for `classicalCompliance`. -/
theorem classicalCompliance_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (b : n → ℝ) :
    classicalCompliance A b = dotProduct b (A⁻¹ *ᵥ b) := by
  rfl

/-- QSVT compliance `C_{QSVT} = (bᵀ u_{QSVT}) τ √(P_succ)`. -/
noncomputable def qsvtCompliance {n : Type*} [Fintype n]
    (b : n → ℝ) (uQSVT : EuclideanSpace ℝ n) (τ pSucc : ℝ) : ℝ :=
  dotProduct b uQSVT.ofLp * τ * Real.sqrt pSucc

/-- Definitional formula for `qsvtCompliance`. -/
theorem qsvtCompliance_def {n : Type*} [Fintype n]
    (b : n → ℝ) (uQSVT : EuclideanSpace ℝ n) (τ pSucc : ℝ) :
    qsvtCompliance b uQSVT τ pSucc = dotProduct b uQSVT.ofLp * τ * Real.sqrt pSucc := by
  rfl

/-- Maximum eigenvalue residual `E_eig = sup_k |λ_k p(λ_k) - 1|` for a nonempty spectrum. -/
noncomputable def maxEigResidual {K : ℕ} [NeZero K] (lam : Fin K → ℝ) (p : ℝ[X]) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k ↦ |lam k * p.eval (lam k) - 1|

/-- Definitional formula for `maxEigResidual`. -/
theorem maxEigResidual_def {K : ℕ} [NeZero K] (lam : Fin K → ℝ) (p : ℝ[X]) :
    maxEigResidual lam p =
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ |lam k * p.eval (lam k) - 1| := by
  rfl

/-- Spectral extension `K × K` matrix `(M_{ext})_{k,ℓ} = λ_k T_{2(n₀+ℓ)+1}(λ_k)`. -/
noncomputable def spectralExtMatrix {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l ↦ lam k * (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k)

/-- Definitional formula for `spectralExtMatrix`. -/
theorem spectralExtMatrix_def {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) :
    spectralExtMatrix n₀ lam =
      Matrix.of fun k l ↦
        lam k * (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k) := by
  rfl

/-- Entry formula for `spectralExtMatrix`. -/
@[simp, grind =]
theorem spectralExtMatrix_apply {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (k l : Fin K) :
    spectralExtMatrix n₀ lam k l =
      lam k * (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval (lam k) := by
  rfl

/-- Spectral extension coefficients `e = M_{ext}⁻¹ r` for the higher-degree Chebyshev terms. -/
noncomputable def spectralExtCoeff {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X]) :
    Fin K → ℝ :=
  (spectralExtMatrix n₀ lam)⁻¹ *ᵥ spectralResidual lam p₀

/-- Definitional formula for `spectralExtCoeff`. -/
theorem spectralExtCoeff_def {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X]) :
    spectralExtCoeff n₀ lam p₀ = (spectralExtMatrix n₀ lam)⁻¹ *ᵥ spectralResidual lam p₀ := by
  rfl

/-- Spectral extension polynomial `p_{ext}(x) = p₀(x) + ∑_{ℓ=0}^{K-1} e_ℓ T_{2(n₀+ℓ)+1}(x)`. -/
noncomputable def spectralExtPoly {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X]) : ℝ[X] :=
  p₀ + ∑ l : Fin K,
    Polynomial.C (spectralExtCoeff n₀ lam p₀ l) *
      Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)

/-- Definitional formula for `spectralExtPoly`. -/
theorem spectralExtPoly_def {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X]) :
    spectralExtPoly n₀ lam p₀ =
      p₀ + ∑ l : Fin K,
        Polynomial.C (spectralExtCoeff n₀ lam p₀ l) *
          Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ) := by
  rfl

/-- Pointwise evaluation of `spectralExtPoly`. -/
@[simp, grind =]
theorem spectralExtPoly_eval {K : ℕ} (n₀ : ℕ) (lam : Fin K → ℝ) (p₀ : ℝ[X]) (x : ℝ) :
    (spectralExtPoly n₀ lam p₀).eval x =
      p₀.eval x + ∑ l : Fin K,
        spectralExtCoeff n₀ lam p₀ l *
          (Polynomial.Chebyshev.T ℝ (2 * (n₀ + l.1) + 1 : ℕ)).eval x := by
  rw [spectralExtPoly_def, Polynomial.eval_add, ← Polynomial.coe_evalRingHom, map_sum]
  simp

end MetricsAndExtension

end Papers.arxiv_2603_03998
