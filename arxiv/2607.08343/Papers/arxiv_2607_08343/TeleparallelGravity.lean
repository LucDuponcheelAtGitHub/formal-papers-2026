module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Alexandre Landry,
  "Chaplygin and Polytropic Kantowski--Sachs Solutions in Teleparallel F(T) Gravity",
  arXiv:2607.08343 (v2), https://arxiv.org/abs/2607.08343v2.
Original paper copyright (c) 2026 the author(s), licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Covariant Teleparallel `F(T)` Gravity Framework

This module formalizes Subsection 2.1 (Eqs. (2)–(8)) of
`arXiv:2607.08343v2`, defining the covariant coframe–spin-connection geometry, torsion tensor,
teleparallel contortion and superpotential, torsion scalar contraction, covariant field equations,
symmetric and antisymmetric splits, and the Teleparallel Equivalent of General Relativity (TEGR)
limit `F(T) = T + c₀`.

## Main declarations

* `Papers.arxiv_2607_08343.etaMatrix`: Tangent-space Minkowski metric `diag(1, -1, -1, -1)`.
* `Papers.arxiv_2607_08343.spacetimeMetric`: Spacetime metric `g_μν = η_ab h^a_μ h^b_ν`.
* `Papers.arxiv_2607_08343.teleparallelActionIntegrand`: Covariant `F(T)` action integrand
  `h (F(T) / (2 κ) + L_m)`.
* `Papers.arxiv_2607_08343.spinConnCurvature`, `Papers.arxiv_2607_08343.torsionTensor`,
  `Papers.arxiv_2607_08343.teleparallelContortion`,
  `Papers.arxiv_2607_08343.teleparallelSuperpotential`,
  `Papers.arxiv_2607_08343.torsionScalarContraction`: Spin-connection curvature
  `R^a_{bμν}(ω)`, torsion tensor `T^a_{μν}`, contortion, superpotential `S_a^{μν}`, and
  torsion scalar contraction `∑_{a,μ,ν} S_a^{μν} T^a_{μν}`.
* `Papers.arxiv_2607_08343.covariantFieldRHS`, `Papers.arxiv_2607_08343.symFieldRHS`,
  `Papers.arxiv_2607_08343.antisymFieldLHS`, `Papers.arxiv_2607_08343.tegrLagrangian`:
  General covariant, symmetric, and antisymmetric `F(T)` field equation expressions on
  `4 × 4` frames and their TEGR limit `F(T) = T + c₀`.

## Source correspondence

* Section 2 (Subsection 2.1, Eqs. (2)--(8)):
  - Eq. (2): `etaMatrix`, `spacetimeMetric`, `spacetimeMetric_diagonal`.
  - Eq. (3) (`chaplygin_polytropic_KS_FTvarxiv.tex:296-299`): `teleparallelActionIntegrand`.
  - Flat spin connection (`R^a_{bμν}(ω) = 0`) & Eq. (4): `spinConnCurvature`,
    `spinConnCurvature_zero`, `torsionTensor`, `torsionTensor_swap`.
  - Eq. (5) (`chaplygin_polytropic_KS_FTvarxiv.tex:309-312`) & superpotential: `torsionCoord`,
    `torsionTraceVec`, `teleparallelContortion`, `teleparallelSuperpotential`,
    `torsionScalarContraction`.
  - Eqs. (6)--(8) (`chaplygin_polytropic_KS_FTvarxiv.tex:318-334`): `covariantFieldRHS`,
    `loweredSuperpotential`, `symSuperpotential`, `antisymSuperpotential`, `symFieldRHS`,
    `antisymFieldLHS`, `tegrLagrangian`, `covariantFieldRHS_tegrLagrangian`,
    `symFieldRHS_tegrLagrangian`, `antisymFieldLHS_tegrLagrangian`.

## Formalization Notes

* **Superpotential normalization and torsion scalar sign (Eq. (5) vs. Eq. (14))**:
  `teleparallelCoordSuperpotential` defines the unhalved Krššák--Saridakis superpotential
  `S_ρ^{μν} = K^{μν}_ρ + δ^μ_ρ T^ν - δ^ν_ρ T^μ` (`2 S_AP` in Aldrovandi--Pereira normalization).
  Together with the `(+,-,-,-)` signature and the positive-torsion sign convention `T = -T_cov`
  of Eq. (14), `torsionScalarContraction_ksCoframe` in `KantowskiSachsGeometry.lean` gives
  `-(1 / 2) * torsionScalarContraction = T` rather than `+torsionScalarContraction = T`.
* **Covariant and symmetric field equation conventions (Eqs. (6)--(7) vs. Eqs. (16)--(18))**:
  `covariantFieldRHS` adopts the Krššák--Saridakis (2016) index order and spin-connection sign
  `-F_T T^b_{ν a} S_b^{νμ} + F_T ω^b_{a ν} S_b^{νμ}` (vs. `-F_T T^b_{a ν} S_b^{νμ} -
  F_T ω^b_{a ν} S_b^{νμ}` in printed Eq. (6), `chaplygin_polytropic_KS_FTvarxiv.tex:323-324`),
  required for the Kantowski--Sachs spin-connection cancellations in `covariantFieldRHS_ksCoframe`.
  `symFieldRHS` uses `-(η_{ab} / 2) (F - T F_T)` (vs. `+(η_{ab} / 2) (F - T F_T)` in printed
  Eq. (7), `chaplygin_polytropic_KS_FTvarxiv.tex:329-330`) under `T = -T_cov` and
  `F(T) = -F_cov(-T)` so that `symFieldRHS_ksCoframe` matches Eqs. (16)--(18) directly. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_08343

open Matrix

/-! ### Tangent-Space Minkowski Metric, Spacetime Metric, and Action Integrand -/

/-- The four-dimensional tangent-space Minkowski metric
`η_ab = diag(1, -1, -1, -1)` in orthonormal tangent-space coordinates. -/
def etaMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![1, -1, -1, -1]

/-- Definitional expansion of `etaMatrix`. -/
theorem etaMatrix_def : etaMatrix = Matrix.diagonal ![1, -1, -1, -1] := by rfl

/-- The tangent-space Minkowski metric `etaMatrix` is symmetric. -/
@[simp]
theorem etaMatrix_transpose : etaMatrixᵀ = etaMatrix := by
  rw [etaMatrix_def, Matrix.diagonal_transpose]

/-- The square of the tangent-space Minkowski metric `etaMatrix` is the identity matrix. -/
@[simp]
theorem etaMatrix_mul_etaMatrix : etaMatrix * etaMatrix = 1 := by
  rw [etaMatrix_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;> norm_num

/-- The determinant of the tangent-space Minkowski metric `etaMatrix` is `-1`. -/
@[simp]
theorem det_etaMatrix : Matrix.det etaMatrix = -1 := by
  rw [etaMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]
  norm_num

/-- The four-dimensional spacetime metric `g_μν = η_ab h^a_μ h^b_ν` constructed from a
coframe matrix `h` and the tangent-space Minkowski metric `etaMatrix`. -/
def spacetimeMetric (h : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hᵀ * etaMatrix * h

/-- Definitional expansion of `spacetimeMetric`. -/
theorem spacetimeMetric_def (h : Matrix (Fin 4) (Fin 4) ℝ) :
    spacetimeMetric h = hᵀ * etaMatrix * h := by rfl

/-- The spacetime metric constructed from any coframe matrix `h` is symmetric. -/
@[simp]
theorem spacetimeMetric_transpose (h : Matrix (Fin 4) (Fin 4) ℝ) :
    (spacetimeMetric h)ᵀ = spacetimeMetric h := by
  simp [spacetimeMetric_def, Matrix.mul_assoc]

/-- The spacetime metric of the identity coframe is the Minkowski metric `etaMatrix`. -/
@[simp]
theorem spacetimeMetric_one : spacetimeMetric 1 = etaMatrix := by
  simp [spacetimeMetric_def]

/-- Spacetime metric induced by any diagonal coframe `Matrix.diagonal d`. -/
theorem spacetimeMetric_diagonal (d : Fin 4 → ℝ) :
    spacetimeMetric (Matrix.diagonal d) =
      Matrix.diagonal ![d 0 ^ 2, -(d 1) ^ 2, -(d 2) ^ 2, -(d 3) ^ 2] := by
  rw [spacetimeMetric_def, etaMatrix_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- Inverse spacetime metric `g^{μν} = (h⁻¹ η (h⁻¹)ᵀ)^{μν}` associated with an inverse coframe
matrix `hInv` satisfying `hInv μ a = h_a^μ`. -/
def inverseSpacetimeMetric (hInv : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hInv * etaMatrix * hInvᵀ

/-- Definitional expansion of `inverseSpacetimeMetric`. -/
theorem inverseSpacetimeMetric_def (hInv : Matrix (Fin 4) (Fin 4) ℝ) :
    inverseSpacetimeMetric hInv = hInv * etaMatrix * hInvᵀ := by rfl

/-- Inverse spacetime metric induced by a diagonal inverse coframe `Matrix.diagonal dInv`. -/
theorem inverseSpacetimeMetric_diagonal (dInv : Fin 4 → ℝ) :
    inverseSpacetimeMetric (Matrix.diagonal dInv) =
      Matrix.diagonal ![dInv 0 ^ 2, -(dInv 1) ^ 2, -(dInv 2) ^ 2, -(dInv 3) ^ 2] := by
  rw [inverseSpacetimeMetric_def, etaMatrix_def, Matrix.diagonal_transpose,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons] <;>
    ring

/-- The Lagrangian density integrand `h (F(T) / (2 κ) + L_m)` of the covariant teleparallel
`F(T)` gravitational action with minimally coupled matter. -/
noncomputable def teleparallelActionIntegrand (κ : ℝ) (F : ℝ → ℝ) (hDet T Lm : ℝ) : ℝ :=
  hDet * (F T / (2 * κ) + Lm)

/-- Definitional expansion of `teleparallelActionIntegrand`. -/
theorem teleparallelActionIntegrand_def (κ : ℝ) (F : ℝ → ℝ) (hDet T Lm : ℝ) :
    teleparallelActionIntegrand κ F hDet T Lm = hDet * (F T / (2 * κ) + Lm) := by rfl

/-- Evaluation of `teleparallelActionIntegrand`. -/
@[simp, grind =]
theorem teleparallelActionIntegrand_apply (κ : ℝ) (F : ℝ → ℝ) (hDet T Lm : ℝ) :
    teleparallelActionIntegrand κ F hDet T Lm = hDet * (F T / (2 * κ) + Lm) := by rfl

/-- The teleparallel action integrand vanishes when the coframe determinant `hDet` is zero. -/
theorem teleparallelActionIntegrand_zero_det (κ : ℝ) (F : ℝ → ℝ) (T Lm : ℝ) :
    teleparallelActionIntegrand κ F 0 T Lm = 0 := by
  simp

/-! ### Spin-Connection Curvature, Torsion Tensor, Contortion, and Superpotential -/

/-- The curvature tensor components
`R^a_{bμν}(ω) = ∂_μ ω^a_{bν} - ∂_ν ω^a_{bμ} + ∑_c (ω^a_{cμ} ω^c_{bν} - ω^a_{cν} ω^c_{bμ})`
of an inertial spin connection `ω` with partial derivatives `dω a b μ ν = ∂_μ ω^a_{bν}`. -/
def spinConnCurvature (dω : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b μ ν : Fin 4) : ℝ :=
  dω a b μ ν - dω a b ν μ + ∑ c : Fin 4, (ω a c μ * ω c b ν - ω a c ν * ω c b μ)

/-- Definitional expansion of `spinConnCurvature`. -/
theorem spinConnCurvature_def (dω : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b μ ν : Fin 4) :
    spinConnCurvature dω ω a b μ ν =
      dω a b μ ν - dω a b ν μ + ∑ c : Fin 4, (ω a c μ * ω c b ν - ω a c ν * ω c b μ) := by rfl

/-- The spin-connection curvature vanishes when its two spacetime indices coincide. -/
@[simp]
theorem spinConnCurvature_self (dω : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b μ : Fin 4) :
    spinConnCurvature dω ω a b μ μ = 0 := by
  simp [spinConnCurvature_def]

/-- The spin-connection curvature is antisymmetric in its two spacetime indices `μ` and `ν`. -/
theorem spinConnCurvature_swap (dω : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (a b μ ν : Fin 4) :
    spinConnCurvature dω ω a b ν μ = -spinConnCurvature dω ω a b μ ν := by
  simp only [spinConnCurvature_def, Fin.sum_univ_four]
  ring

/-- The spin-connection curvature vanishes identically in the pure Weitzenböck gauge `ω = 0`. -/
@[simp]
theorem spinConnCurvature_zero (a b μ ν : Fin 4) :
    spinConnCurvature 0 0 a b μ ν = 0 := by
  simp [spinConnCurvature_def]

/-- The teleparallel torsion tensor components
`T^a_{μν} = ∂_μ h^a_ν - ∂_ν h^a_μ + ∑_b (ω^a_{bμ} h^b_ν - ω^a_{bν} h^b_μ)`
associated with coframe partial derivatives `dh a μ ν = ∂_μ h^a_ν`, spin connection
`ω a b μ = ω^a_{bμ}`, and coframe `h b ν = h^b_ν`. -/
def torsionTensor (dh ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (a μ ν : Fin 4) : ℝ :=
  dh a μ ν - dh a ν μ + ∑ b : Fin 4, (ω a b μ * h b ν - ω a b ν * h b μ)

/-- Definitional expansion of `torsionTensor`. -/
theorem torsionTensor_def (dh ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (a μ ν : Fin 4) :
    torsionTensor dh ω h a μ ν =
      dh a μ ν - dh a ν μ + ∑ b : Fin 4, (ω a b μ * h b ν - ω a b ν * h b μ) := by rfl

/-- The torsion tensor vanishes when its two spacetime indices coincide. -/
@[simp]
theorem torsionTensor_self (dh ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (a μ : Fin 4) :
    torsionTensor dh ω h a μ μ = 0 := by
  simp [torsionTensor_def]

/-- The torsion tensor is antisymmetric in its two spacetime indices `μ` and `ν`. -/
theorem torsionTensor_swap (dh ω : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h : Matrix (Fin 4) (Fin 4) ℝ) (a μ ν : Fin 4) :
    torsionTensor dh ω h a ν μ = -torsionTensor dh ω h a μ ν := by
  simp only [torsionTensor_def, Fin.sum_univ_four]
  ring

/-- Coordinate-frame torsion components `T^ρ_{μν} = ∑_a h_a^ρ T^a_{μν}` computed from the
inverse coframe `hInv ρ a = h_a^ρ` and tangent-frame torsion `T a μ ν = T^a_{μν}`. -/
def torsionCoord (hInv : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ρ μ ν : Fin 4) : ℝ :=
  ∑ a : Fin 4, hInv ρ a * T a μ ν

/-- Definitional expansion of `torsionCoord`. -/
theorem torsionCoord_def (hInv : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (ρ μ ν : Fin 4) :
    torsionCoord hInv T ρ μ ν = ∑ a : Fin 4, hInv ρ a * T a μ ν := by rfl

/-- Covariant torsion components `T_{ρμν} = ∑_σ g_{ρσ} T^σ_{μν}` in coordinate indices. -/
def torsionLower (g : Matrix (Fin 4) (Fin 4) ℝ) (hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (ρ μ ν : Fin 4) : ℝ :=
  ∑ σ : Fin 4, g ρ σ * torsionCoord hInv T σ μ ν

/-- Definitional expansion of `torsionLower`. -/
theorem torsionLower_def (g : Matrix (Fin 4) (Fin 4) ℝ) (hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (ρ μ ν : Fin 4) :
    torsionLower g hInv T ρ μ ν = ∑ σ : Fin 4, g ρ σ * torsionCoord hInv T σ μ ν := by rfl

/-- Contraction torsion vector `T_μ = ∑_α T^α_{μα}` formed from the coordinate torsion
components. -/
def torsionTraceVec (hInv : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) : ℝ :=
  ∑ α : Fin 4, torsionCoord hInv T α μ α

/-- Definitional expansion of `torsionTraceVec`. -/
theorem torsionTraceVec_def (hInv : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ : Fin 4) :
    torsionTraceVec hInv T μ = ∑ α : Fin 4, torsionCoord hInv T α μ α := by rfl

/-- Raised teleparallel contortion tensor
`K^{μν}_ρ = (1/2) ∑_{α,β} g^{μα} g^{νβ} (T_{βα ρ} - T_{αβ ρ} + T_{ρα β})`,
antisymmetric in `(μ, ν)`. -/
noncomputable def teleparallelContortion (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν ρ : Fin 4) : ℝ :=
  let g := spacetimeMetric h
  let gInv := inverseSpacetimeMetric hInv
  (1 / 2) * ∑ α : Fin 4, ∑ β : Fin 4,
    gInv μ α * gInv ν β *
      (torsionLower g hInv T β α ρ - torsionLower g hInv T α β ρ +
        torsionLower g hInv T ρ α β)

/-- Definitional expansion of `teleparallelContortion`. -/
theorem teleparallelContortion_def (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν ρ : Fin 4) :
    teleparallelContortion h hInv T μ ν ρ =
      (1 / 2) * ∑ α : Fin 4, ∑ β : Fin 4,
        inverseSpacetimeMetric hInv μ α * inverseSpacetimeMetric hInv ν β *
          (torsionLower (spacetimeMetric h) hInv T β α ρ -
            torsionLower (spacetimeMetric h) hInv T α β ρ +
            torsionLower (spacetimeMetric h) hInv T ρ α β) := by rfl

/-- Standard Krššák--Saridakis teleparallel superpotential components `S_ρ^{μν}` in coordinate
indices: `S_ρ^{μν} = K^{μν}_ρ + δ^μ_ρ ∑_α g^{να} T_α - δ^ν_ρ ∑_α g^{μα} T_α` (unhalved, i.e.,
`2 S_AP` relative to the Aldrovandi--Pereira superpotential so
`T_cov = (1 / 2) S_a^{μν} T^a_{μν} = -T_KS`; see `torsionScalarContraction_ksCoframe` for the
reconciliation with Eq. (5) and Eq. (14)). -/
noncomputable def teleparallelCoordSuperpotential (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (ρ μ ν : Fin 4) : ℝ :=
  let gInv := inverseSpacetimeMetric hInv
  teleparallelContortion h hInv T μ ν ρ +
    (if μ = ρ then ∑ α : Fin 4, gInv ν α * torsionTraceVec hInv T α else 0) -
    (if ν = ρ then ∑ α : Fin 4, gInv μ α * torsionTraceVec hInv T α else 0)

/-- Definitional expansion of `teleparallelCoordSuperpotential`. -/
theorem teleparallelCoordSuperpotential_def (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (ρ μ ν : Fin 4) :
    teleparallelCoordSuperpotential h hInv T ρ μ ν =
      teleparallelContortion h hInv T μ ν ρ +
        (if μ = ρ then ∑ α : Fin 4, inverseSpacetimeMetric hInv ν α * torsionTraceVec hInv T α
          else 0) -
        (if ν = ρ then ∑ α : Fin 4, inverseSpacetimeMetric hInv μ α * torsionTraceVec hInv T α
          else 0) := by rfl

/-- Mixed tangent–spacetime teleparallel superpotential `S_a^{μν} = ∑_ρ h_a^ρ S_ρ^{μν}`
built from the coframe `h`, inverse coframe `hInv ρ a = h_a^ρ`, and torsion tensor `T`. -/
noncomputable def teleparallelSuperpotential (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (a μ ν : Fin 4) : ℝ :=
  ∑ ρ : Fin 4, hInv ρ a * teleparallelCoordSuperpotential h hInv T ρ μ ν

/-- Definitional expansion of `teleparallelSuperpotential`. -/
theorem teleparallelSuperpotential_def (h hInv : Matrix (Fin 4) (Fin 4) ℝ)
    (T : Fin 4 → Fin 4 → Fin 4 → ℝ) (a μ ν : Fin 4) :
    teleparallelSuperpotential h hInv T a μ ν =
      ∑ ρ : Fin 4, hInv ρ a * teleparallelCoordSuperpotential h hInv T ρ μ ν := by rfl

/-- The torsion scalar contraction `∑_{a,μ,ν} S_a^{μν} T^a_{μν}` formed from a superpotential
`S` and torsion tensor `T` (Eq. (5); with the unhalved `teleparallelCoordSuperpotential` and the
Section 2.2 positive-`T` sign of Eq. (14), `-(1 / 2)` times this contraction equals `T`). -/
def torsionScalarContraction (S T : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, S a μ ν * T a μ ν

/-- Definitional expansion of `torsionScalarContraction`. -/
theorem torsionScalarContraction_def (S T : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    torsionScalarContraction S T =
      ∑ a : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, S a μ ν * T a μ ν := by rfl

/-- The torsion scalar contraction vanishes when the torsion tensor is identically zero. -/
@[simp]
theorem torsionScalarContraction_zero_right (S : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    torsionScalarContraction S 0 = 0 := by
  simp [torsionScalarContraction_def]

/-! ### Covariant, Symmetric, and Antisymmetric `F(T)` Field Equations and TEGR Limit -/

/-- Right-hand side of the covariant `F(T)` field equation in the Krššák–Saridakis convention:
`h⁻¹ F_T ∂_ν(h S_a^{μν}) + F_{TT} S_a^{μν} ∂_ν T + (F/2) h_a^μ - F_T T^b_{ν a} S_b^{νμ}`
`+ F_T ω^b_{a ν} S_b^{νμ}`, where `hInv μ a = h_a^μ`, `divHS a μ = ∑_ν ∂_ν(h S_a^{μν})`,
and `T^b_{ν a} = ∑_α h_a^α T^b_{ν α}` (reconciling the printed `-F_T T^b_{a ν}` and
`-F_T ω^b_{a ν}` signs in Eq. (6) with the Krššák--Saridakis covariant equations needed for
`covariantFieldRHS_ksCoframe`). -/
noncomputable def covariantFieldRHS (F : ℝ → ℝ) (T : ℝ) (dT : Fin 4 → ℝ) (hDet : ℝ)
    (hInv : Matrix (Fin 4) (Fin 4) ℝ) (divHS : Fin 4 → Fin 4 → ℝ)
    (S torsion ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ a : Fin 4) : ℝ :=
  hDet⁻¹ * deriv F T * divHS a μ +
    deriv (deriv F) T * ∑ ν : Fin 4, S a μ ν * dT ν +
    (F T / 2) * hInv μ a -
    deriv F T * ∑ b : Fin 4, ∑ ν : Fin 4, (∑ α : Fin 4, hInv α a * torsion b ν α) * S b ν μ +
    deriv F T * ∑ b : Fin 4, ∑ ν : Fin 4, ω b a ν * S b ν μ

/-- Definitional expansion of `covariantFieldRHS`. -/
theorem covariantFieldRHS_def (F : ℝ → ℝ) (T : ℝ) (dT : Fin 4 → ℝ) (hDet : ℝ)
    (hInv : Matrix (Fin 4) (Fin 4) ℝ) (divHS : Fin 4 → Fin 4 → ℝ)
    (S torsion ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ a : Fin 4) :
    covariantFieldRHS F T dT hDet hInv divHS S torsion ω μ a =
      hDet⁻¹ * deriv F T * divHS a μ +
        deriv (deriv F) T * ∑ ν : Fin 4, S a μ ν * dT ν +
        (F T / 2) * hInv μ a -
        deriv F T * ∑ b : Fin 4, ∑ ν : Fin 4,
          (∑ α : Fin 4, hInv α a * torsion b ν α) * S b ν μ +
        deriv F T * ∑ b : Fin 4, ∑ ν : Fin 4, ω b a ν * S b ν μ := by rfl

/-- Tangent-lowered superpotential components
`S^μ_{a b} = ∑_{ν, c} η_{b c} h^c_ν S_a^{ν μ}` associated with a coframe `h` and
superpotential `S`, matching the derivative index contracting with `∂_μ T` in
`covariantFieldRHS`. -/
def loweredSuperpotential (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ a b : Fin 4) : ℝ :=
  ∑ ν : Fin 4, ∑ c : Fin 4, etaMatrix b c * h c ν * S a ν μ

/-- Definitional expansion of `loweredSuperpotential`. -/
theorem loweredSuperpotential_def (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ a b : Fin 4) :
    loweredSuperpotential h S μ a b =
      ∑ ν : Fin 4, ∑ c : Fin 4, etaMatrix b c * h c ν * S a ν μ := by rfl

/-- Symmetrized tangent superpotential `S^μ_{(ab)} = (S^μ_{ab} + S^μ_{ba}) / 2`. -/
noncomputable def symSuperpotential (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ a b : Fin 4) : ℝ :=
  (loweredSuperpotential h S μ a b + loweredSuperpotential h S μ b a) / 2

/-- Definitional expansion of `symSuperpotential`. -/
theorem symSuperpotential_def (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ a b : Fin 4) :
    symSuperpotential h S μ a b =
      (loweredSuperpotential h S μ a b + loweredSuperpotential h S μ b a) / 2 := by rfl

/-- Antisymmetrized tangent superpotential `S^μ_{[ab]} = (S^μ_{ab} - S^μ_{ba}) / 2`. -/
noncomputable def antisymSuperpotential (h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ a b : Fin 4) : ℝ :=
  (loweredSuperpotential h S μ a b - loweredSuperpotential h S μ b a) / 2

/-- Definitional expansion of `antisymSuperpotential`. -/
theorem antisymSuperpotential_def (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ a b : Fin 4) :
    antisymSuperpotential h S μ a b =
      (loweredSuperpotential h S μ a b - loweredSuperpotential h S μ b a) / 2 := by rfl

/-- The symmetric covariant `F(T)` field equation right-hand side
`F_T G̊_{ab} + F_{TT} ∑_μ S^μ_{(ab)} ∂_μ T - (η_{ab} / 2) (F - T F_T)`
(using the positive torsion scalar sign `T = -T_cov` and `F(T) = -F_cov(-T)` relative to
Eq. (7)). -/
noncomputable def symFieldRHS (G_ricci h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ)
    (a b : Fin 4) : ℝ :=
  deriv F T * G_ricci a b +
    deriv (deriv F) T * ∑ μ : Fin 4, symSuperpotential h S μ a b * dT μ -
    (etaMatrix a b / 2) * (F T - T * deriv F T)

/-- Definitional expansion of `symFieldRHS`. -/
theorem symFieldRHS_def (G_ricci h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ)
    (a b : Fin 4) :
    symFieldRHS G_ricci h S dT F T a b =
      deriv F T * G_ricci a b +
        deriv (deriv F) T * ∑ μ : Fin 4, symSuperpotential h S μ a b * dT μ -
        (etaMatrix a b / 2) * (F T - T * deriv F T) := by rfl

/-- The antisymmetric covariant `F(T)` consistency expression
`F_{TT} ∑_μ S^μ_{[ab]} ∂_μ T` whose vanishing `0 = F_{TT} S^μ_{[ab]} ∂_μ T` constitutes Eq. (8). -/
noncomputable def antisymFieldLHS (h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ)
    (a b : Fin 4) : ℝ :=
  deriv (deriv F) T * ∑ μ : Fin 4, antisymSuperpotential h S μ a b * dT μ

/-- Definitional expansion of `antisymFieldLHS`. -/
theorem antisymFieldLHS_def (h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ)
    (a b : Fin 4) :
    antisymFieldLHS h S dT F T a b =
      deriv (deriv F) T * ∑ μ : Fin 4, antisymSuperpotential h S μ a b * dT μ := by rfl

/-- The antisymmetric field expression vanishes on diagonal indices `a = b`. -/
@[simp]
theorem antisymFieldLHS_self (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ) (a : Fin 4) :
    antisymFieldLHS h S dT F T a a = 0 := by
  simp [antisymFieldLHS_def, antisymSuperpotential_def]

/-- The antisymmetric field expression flips sign under swapping tangent indices `a` and `b`. -/
theorem antisymFieldLHS_swap (h : Matrix (Fin 4) (Fin 4) ℝ) (S : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (dT : Fin 4 → ℝ) (F : ℝ → ℝ) (T : ℝ) (a b : Fin 4) :
    antisymFieldLHS h S dT F T b a = -antisymFieldLHS h S dT F T a b := by
  simp only [antisymFieldLHS_def, antisymSuperpotential_def, Fin.sum_univ_four]
  ring

/-- The Teleparallel Equivalent of General Relativity (TEGR) Lagrangian `F(T) = T + c₀` with
cosmological constant term `c₀`. -/
def tegrLagrangian (c₀ T : ℝ) : ℝ := T + c₀

/-- Definitional expansion of `tegrLagrangian`. -/
theorem tegrLagrangian_def (c₀ T : ℝ) : tegrLagrangian c₀ T = T + c₀ := by rfl

/-- Evaluation of `tegrLagrangian`. -/
@[simp, grind =]
theorem tegrLagrangian_apply (c₀ T : ℝ) : tegrLagrangian c₀ T = T + c₀ := by rfl

/-- The first derivative `F_T` of the TEGR Lagrangian `F(T) = T + c₀` is identically `1`. -/
@[simp]
theorem deriv_tegrLagrangian (c₀ T : ℝ) : deriv (tegrLagrangian c₀) T = 1 := by
  have h : HasDerivAt (tegrLagrangian c₀) (1 + 0) T :=
    (hasDerivAt_id T).add (hasDerivAt_const T c₀)
  simpa using h.deriv

/-- The second derivative `F_{TT}` of the TEGR Lagrangian `F(T) = T + c₀` vanishes identically. -/
@[simp]
theorem deriv_deriv_tegrLagrangian (c₀ T : ℝ) : deriv (deriv (tegrLagrangian c₀)) T = 0 := by
  have h : deriv (tegrLagrangian c₀) = fun _ ↦ (1 : ℝ) := by
    ext s
    exact deriv_tegrLagrangian c₀ s
  rw [h, deriv_const]

/-- In the TEGR limit `F(T) = T + c₀`, the covariant field equation right-hand side reduces to
the linear Einstein–Cartan/TEGR tensorial combination with cosmological term `(c₀ / 2) h_a^μ`. -/
theorem covariantFieldRHS_tegrLagrangian (c₀ T : ℝ) (dT : Fin 4 → ℝ) (hDet : ℝ)
    (hInv : Matrix (Fin 4) (Fin 4) ℝ) (divHS : Fin 4 → Fin 4 → ℝ)
    (S torsion ω : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ a : Fin 4) :
    covariantFieldRHS (tegrLagrangian c₀) T dT hDet hInv divHS S torsion ω μ a =
      hDet⁻¹ * divHS a μ + ((T + c₀) / 2) * hInv μ a -
        (∑ b : Fin 4, ∑ ν : Fin 4, (∑ α : Fin 4, hInv α a * torsion b ν α) * S b ν μ) +
        (∑ b : Fin 4, ∑ ν : Fin 4, ω b a ν * S b ν μ) := by
  simp only [covariantFieldRHS_def, deriv_tegrLagrangian, deriv_deriv_tegrLagrangian,
    tegrLagrangian_apply]
  ring

/-- In the TEGR limit `F(T) = T + c₀`, the antisymmetric field equation expression
`F_{TT} S^μ_{[ab]} ∂_μ T` vanishes identically for all coframes and spin connections. -/
@[simp]
theorem antisymFieldLHS_tegrLagrangian (c₀ : ℝ) (h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (T : ℝ) (a b : Fin 4) :
    antisymFieldLHS h S dT (tegrLagrangian c₀) T a b = 0 := by
  simp [antisymFieldLHS_def]

/-- In the TEGR limit `F(T) = T + c₀`, the symmetric field equation right-hand side reduces to
the Einstein tensor minus the cosmological constant contribution `G̊_{ab} - (η_{ab} / 2) c₀`. -/
theorem symFieldRHS_tegrLagrangian (c₀ : ℝ) (G_ricci h : Matrix (Fin 4) (Fin 4) ℝ)
    (S : Fin 4 → Fin 4 → Fin 4 → ℝ) (dT : Fin 4 → ℝ) (T : ℝ) (a b : Fin 4) :
    symFieldRHS G_ricci h S dT (tegrLagrangian c₀) T a b =
      G_ricci a b - (etaMatrix a b / 2) * c₀ := by
  simp only [symFieldRHS_def, deriv_tegrLagrangian, deriv_deriv_tegrLagrangian,
    tegrLagrangian_apply]
  ring

end Papers.arxiv_2607_08343
