module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v2),
   https://arxiv.org/abs/2602.22501v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weyl–Lewis–Papapetrou Metric, Quadratures, and Reduced Einstein Equations

Formalizes the Weyl–Lewis–Papapetrou (WLP) coordinate geometry, algebraic metric relations,
quadrature systems for $(\Omega, \gamma, q)$, reduced axisymmetric stationary vacuum Einstein
equations, integrability and closedness of the associated $1$-forms, axis regularity limit,
and horizon lapse behavior from Section 2 (`double_periodic_Kerr.tex:125-188, 253-280`) of
Ortiz and Peraza (`arXiv:2602.22501v2`).

## Main declarations

* `Papers.arxiv_2602_22501.wlpEta`, `wlpW`, `wlpV`, `wlpExpTwoU`, `wlpGamma`, `wlpU`,
  `wlpMetric`, `wlpBilin`, `wlpSpatialMetric`: WLP metric functions and 4D Lorentzian coordinate
  metric $ds^2 = -V\,dt^2 + 2W\,dt\,d\phi + \eta\,d\phi^2 + e^{2u}(d\rho^2 + dz^2)$.
* `Papers.arxiv_2602_22501.wlpLorentzFrame`, `wlpLorentzFrameMatrix_mul_wlpMetric_mul_transpose`:
  explicit diagonalization to $\mathrm{diag}(-1, 1, 1, 1)$ establishing Lorentzian signature
  $(1, 3)$ on $\{\rho > 0\}$.
* `Papers.arxiv_2602_22501.IsOmegaQuadratureOn`, `IsGammaQuadratureOn`, `IsQQuadratureOn`,
  `IsReducedEinsteinOn`, `qOneFormRho`, `qOneFormZ`: quadrature systems and reduced Einstein PDEs.
* `Papers.arxiv_2602_22501.isOmegaQuadrature_integrable_iff`,
  `isGammaQuadrature_iff_isQQuadrature`, `qOneForm_closed_of_isReducedEinstein`:
  integrability of $\Omega$ iff `REE2`, equivalence of the $\gamma$ and $q$ quadratures, and
  closedness of the $q$ $1$-form under `REE1` and `REE2`.
* `Papers.arxiv_2602_22501.tendsto_axis_regularity_iff`: equivalence between axis regularity
  $\lim_{\rho_0 \to 0^+} \sqrt{\eta(\rho_0, z)} / \int_0^{\rho_0} e^{u(\rho, z)}\,d\rho = 1$
  and $q(0, z) = 0$.
* `Papers.arxiv_2602_22501.literal_def1_gamma_inconsistent`,
  `literal_horizon_bc_lapse_blows_up`, `literal_spatial_metric_degenerate`,
  `wlpNullGenerator_norm_erratum`: formal counterexamples and clarifications documented in
  `Papers/arxiv_2602_22501/README.md` (`## Formalization Notes`).

## Source correspondence

* `double_periodic_Kerr.tex:129-169` (`Eqs. (1)-(10)`): WLP metric, algebraic
  relations, quadratures, and reduced Einstein equations.
* `double_periodic_Kerr.tex:170-187` (`Eqs. (13)-(14)`): axis regularity
  condition and $q$-quadrature.
* `double_periodic_Kerr.tex:253-279`: spatial quotient metric, null generator, and horizon lapse.

## Formalization Notes

* Line 245 (`Definition 1`): $\gamma = q + \ln\rho + \frac{1}{2}\sigma$ omits a second
  $\frac{1}{2}\sigma$ and should be $\gamma = q + \ln\rho + \sigma$
  (`literal_def1_gamma_inconsistent`).
* Lines 232 and 278: $\rho\,\partial_\rho\sigma \to 2$ has the wrong sign and should be $-2$
  (`literal_horizon_bc_lapse_blows_up`, matching line 427).
* Line 259: $h = \eta\,d\rho^2 + \eta^{-1}\mathfrak{q}$ is a typo for
  $\eta\,d\phi^2 + \eta^{-1}\mathfrak{q}$ (`literal_spatial_metric_degenerate`).
* Lines 130, 139, 270: $ds^2$ with $+2W\,dt\,d\phi$ and $W = \eta\Omega$ makes
  $\partial_t - \Omega_H \partial_\phi$ (or $\partial_t + \Omega_H \partial_\phi$ when
  $W = -\eta\Omega$) the null generator at $\rho = 0$ (`wlpNullGenerator_norm_erratum`).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Matrix Topology

/-! ### 1. Algebraic Weyl–Lewis–Papapetrou Metric Relations -/

section AlgebraicMetric

/-- Metric coefficient $\eta(\rho, z) = \rho^2 e^{\sigma(\rho, z)}$ (`Eq. (6)`). -/
def wlpEta (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 ^ 2 * Real.exp (σ p)

theorem wlpEta_def (σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpEta σ p = p.1 ^ 2 * Real.exp (σ p) := by rfl

@[simp, grind =]
theorem wlpEta_apply (σ : ℝ × ℝ → ℝ) (ρ z : ℝ) :
    wlpEta σ (ρ, z) = ρ ^ 2 * Real.exp (σ (ρ, z)) := by rfl

theorem wlpEta_pos {σ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    0 < wlpEta σ p := by
  rw [wlpEta_def]
  exact mul_pos (sq_pos_of_ne_zero hp) (Real.exp_pos _)

theorem wlpEta_ne_zero {σ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    wlpEta σ p ≠ 0 :=
  (wlpEta_pos hp).ne'

/-- Cross-term metric coefficient $W = \eta \Omega$ (`Eq. (3)`). -/
def wlpW (σ Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  wlpEta σ p * Ω p

theorem wlpW_def (σ Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpW σ Ω p = wlpEta σ p * Ω p := by rfl

/-- Lapse-related metric coefficient $V = (\rho^2 - W^2) / \eta$ (`Eq. (1)`, `:140`). -/
def wlpV (σ Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.1 ^ 2 - wlpW σ Ω p ^ 2) / wlpEta σ p

theorem wlpV_def (σ Ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpV σ Ω p = (p.1 ^ 2 - wlpW σ Ω p ^ 2) / wlpEta σ p := by rfl

theorem wlpV_eq_exp_sub {σ Ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    wlpV σ Ω p = Real.exp (-σ p) - wlpEta σ p * Ω p ^ 2 := by
  rw [wlpV_def, wlpW_def, wlpEta_def, Real.exp_neg]
  field_simp [hp]

/-- Conformal factor $e^{2u} = e^{2\gamma} / \eta$ (`:141`). -/
def wlpExpTwoU (σ γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (2 * γ p) / wlpEta σ p

theorem wlpExpTwoU_def (σ γ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpExpTwoU σ γ p = Real.exp (2 * γ p) / wlpEta σ p := by rfl

/-- Repaired conformal relation $\gamma = q + \ln\rho + \sigma$ (consistent with `:141`, `:142`,
`Eq. (13)`, and `Eq. (8)` / `q`-quadrature `:180`). -/
def wlpGamma (q σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q p + Real.log p.1 + σ p

theorem wlpGamma_def (q σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpGamma q σ p = q p + Real.log p.1 + σ p := by rfl

/-- Axis-regularity exponent $u = q + \sigma / 2$ (`Eq. (13)`). -/
def wlpU (q σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  q p + σ p / 2

theorem wlpU_def (q σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpU q σ p = q p + σ p / 2 := by rfl

theorem wlpU_eq_sub_sigma_half (q σ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    wlpU q σ p - σ p / 2 = q p := by
  rw [wlpU_def]; ring

theorem wlpExpTwoU_wlpGamma {q σ : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : 0 < p.1) :
    wlpExpTwoU σ (wlpGamma q σ) p = Real.exp (2 * wlpU q σ p) := by
  rw [wlpExpTwoU_def, wlpGamma_def, wlpEta_def, wlpU_def]
  have hlog : Real.exp (2 * Real.log p.1) = p.1 ^ 2 := by
    rw [show (2 : ℝ) * Real.log p.1 = Real.log (p.1 ^ 2) by rw [Real.log_pow]; ring]
    exact Real.exp_log (sq_pos_of_pos hp)
  rw [show 2 * (q p + Real.log p.1 + σ p) =
      (2 * (q p + σ p / 2) + σ p) + 2 * Real.log p.1 by ring]
  rw [Real.exp_add, Real.exp_add, hlog]
  have hp2 : p.1 ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne'
  field_simp [hp2]

/-- Four-dimensional WLP spacetime metric matrix in coordinates `(t, ρ, z, φ)` (`Eq. (1)`):
`ds² = -V dt² + 2 W dt dφ + η dφ² + e^{2u}(dρ² + dz²)`. -/
def wlpMetric (V W η expTwoU : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![
    ![-V, 0, 0, W],
    ![0, expTwoU, 0, 0],
    ![0, 0, expTwoU, 0],
    ![W, 0, 0, η] ]

theorem wlpMetric_def (V W η expTwoU : ℝ) :
    wlpMetric V W η expTwoU = Matrix.of ![
      ![-V, 0, 0, W],
      ![0, expTwoU, 0, 0],
      ![0, 0, expTwoU, 0],
      ![W, 0, 0, η] ] := by rfl

theorem isSymm_wlpMetric (V W η expTwoU : ℝ) : (wlpMetric V W η expTwoU).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [wlpMetric_def]

/-- Associated symmetric bilinear form on `Fin 4 → ℝ`. -/
def wlpBilin (V W η expTwoU : ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (wlpMetric V W η expTwoU *ᵥ v)

theorem wlpBilin_eq (V W η expTwoU : ℝ) (u v : Fin 4 → ℝ) :
    wlpBilin V W η expTwoU u v =
      -V * (u 0 * v 0) + W * (u 0 * v 3 + u 3 * v 0) + η * (u 3 * v 3) +
        expTwoU * (u 1 * v 1 + u 2 * v 2) := by
  simp [wlpBilin, wlpMetric_def, dotProduct, Matrix.mulVec, Fin.sum_univ_four]
  ring

/-- Three-dimensional spatial quotient metric `h = η dφ² + η⁻¹ qsf` in `(ρ, z, φ)` (`:259`,
with `dρ²` corrected to `dφ²`). -/
def wlpSpatialMetric (η expTwoGamma : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![expTwoGamma / η, 0, 0],
    ![0, expTwoGamma / η, 0],
    ![0, 0, η] ]

theorem wlpSpatialMetric_def (η expTwoGamma : ℝ) :
    wlpSpatialMetric η expTwoGamma = Matrix.of ![
      ![expTwoGamma / η, 0, 0],
      ![0, expTwoGamma / η, 0],
      ![0, 0, η] ] := by rfl

/-- Determinant of the `(t, φ)` metric block equals `-ρ²`. -/
theorem det_wlpMetric_t_phi {σ Ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    (Matrix.of ![![-wlpV σ Ω p, wlpW σ Ω p], ![wlpW σ Ω p, wlpEta σ p] ]).det = -(p.1 ^ 2) := by
  have hη : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp
  simp only [Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [wlpV_def]
  field_simp [hη]
  ring

/-- Determinant of the full 4D WLP metric equals `-ρ² * expTwoU²`. -/
theorem det_wlpMetric {V W η expTwoU ρ : ℝ} (hη : η ≠ 0) (hV : V = (ρ ^ 2 - W ^ 2) / η) :
    (wlpMetric V W η expTwoU).det = -(ρ ^ 2 * expTwoU ^ 2) := by
  subst hV
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Matrix.det_fin_zero, wlpMetric_def, Matrix.of_apply, Fin.succAbove,
    Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]
  field_simp [hη]
  ring

/-- Explicit Lorentzian orthonormal frame for `wlpMetric` when `V = (ρ² - W²) / η`,
`0 < η`, `0 < expTwoU`, and `0 < ρ`. -/
def wlpLorentzFrame (W η expTwoU ρ : ℝ) : Fin 4 → Fin 4 → ℝ
  | 0 => ![Real.sqrt η / ρ, 0, 0, -(W / (ρ * Real.sqrt η))]
  | 1 => ![0, 1 / Real.sqrt expTwoU, 0, 0]
  | 2 => ![0, 0, 1 / Real.sqrt expTwoU, 0]
  | 3 => ![0, 0, 0, 1 / Real.sqrt η]

/-- Matrix whose rows form `wlpLorentzFrame`. -/
def wlpLorentzFrameMatrix (W η expTwoU ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (wlpLorentzFrame W η expTwoU ρ)

/-- Congruence diagonalization `E * g * Eᵀ = diag(-1, 1, 1, 1)` establishing Lorentzian
signature `(1, 3)` on `{ρ > 0}` when `η > 0` and `e^{2u} > 0`. -/
theorem wlpLorentzFrameMatrix_mul_wlpMetric_mul_transpose
    {V W η expTwoU ρ : ℝ} (hρ : 0 < ρ) (hη : 0 < η) (hu : 0 < expTwoU)
    (hV : V = (ρ ^ 2 - W ^ 2) / η) :
    wlpLorentzFrameMatrix W η expTwoU ρ * wlpMetric V W η expTwoU *
        (wlpLorentzFrameMatrix W η expTwoU ρ)ᵀ =
      Matrix.diagonal ![-1, 1, 1, 1] := by
  have hsη : Real.sqrt η ≠ 0 := (Real.sqrt_pos.mpr hη).ne'
  have hsu : Real.sqrt expTwoU ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hη0 : η ≠ 0 := hη.ne'
  have hsqη : Real.sqrt η ^ 2 = η := Real.sq_sqrt hη.le
  have hsqu : Real.sqrt expTwoU ^ 2 = expTwoU := Real.sq_sqrt hu.le
  subst hV
  have hEt : (wlpLorentzFrameMatrix W η expTwoU ρ)ᵀ =
      Matrix.of (fun i j ↦ wlpLorentzFrame W η expTwoU ρ j i) := rfl
  rw [hEt]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [wlpLorentzFrameMatrix, Matrix.mul_apply, wlpLorentzFrame, wlpMetric_def,
      Fin.sum_univ_four] <;>
    field_simp [hρ0, hη0, hsη, hsu]
  all_goals (try rw [hsqη])
  all_goals (try rw [hsqu])
  all_goals (try exact Or.inl (by ring))
  all_goals ring

/-- Ergosphere characterization (`:976` footnote): `∂_t` is spacelike iff `V < 0`
(null iff `V = 0`, timelike iff `V > 0`). -/
theorem ergosphere_spacelike_iff (V W η expTwoU : ℝ) :
    0 < wlpBilin V W η expTwoU ![1, 0, 0, 0] ![1, 0, 0, 0] ↔ V < 0 := by
  rw [wlpBilin_eq]
  simp

/-- Exact norm of `∂_t + c ∂_φ` under `wlpMetric`: equals `-ρ² / η + η (c + W / η)²`.
In particular, with `W = η Ω`, `∂_t - Ω ∂_φ` (not `∂_t + Ω ∂_φ` unless `Ω = 0`) has
vanishing norm `-ρ² / η` at `ρ = 0`, whereas `∂_t + Ω ∂_φ` has norm `-ρ² / η + 4 η Ω²`
(`:130`, `:139`, `:270`). -/
theorem wlpNullGenerator_norm_erratum {V W η expTwoU ρ c : ℝ} (hη : η ≠ 0)
    (hV : V = (ρ ^ 2 - W ^ 2) / η) :
    wlpBilin V W η expTwoU ![1, 0, 0, c] ![1, 0, 0, c] =
      -(ρ ^ 2 / η) + η * (c + W / η) ^ 2 := by
  subst hV
  rw [wlpBilin_eq]
  simp
  field_simp [hη]
  ring

end AlgebraicMetric

/-! ### 2. Quadrature Systems and Reduced Einstein Equations -/

section QuadraturesAndREE

/-- Quadrature system `Eq. (7)` (`:146`) for the twist potential `Ω` on `D`:
`∂_z Ω = ρ ∂_ρ ω / η²` and `∂_ρ Ω = -ρ ∂_z ω / η²`. -/
def IsOmegaQuadratureOn (σ ω Ω : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D,
    partialZ Ω p = p.1 * partialRho ω p / wlpEta σ p ^ 2 ∧
      partialRho Ω p = -(p.1 * partialZ ω p / wlpEta σ p ^ 2)

theorem isOmegaQuadratureOn_def (σ ω Ω : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsOmegaQuadratureOn σ ω Ω D ↔
      ∀ p ∈ D,
        partialZ Ω p = p.1 * partialRho ω p / wlpEta σ p ^ 2 ∧
          partialRho Ω p = -(p.1 * partialZ ω p / wlpEta σ p ^ 2) :=
  Iff.rfl

/-- Quadrature system `Eq. (8)` (`:148-150`) for `γ` on `D`. -/
def IsGammaQuadratureOn (σ ω γ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D,
    partialZ γ p =
        p.1 / (2 * wlpEta σ p ^ 2) *
          (partialRho (wlpEta σ) p * partialZ (wlpEta σ) p + partialRho ω p * partialZ ω p) ∧
      partialRho γ p =
        p.1 / (4 * wlpEta σ p ^ 2) *
          (partialRho (wlpEta σ) p ^ 2 - partialZ (wlpEta σ) p ^ 2 +
            partialRho ω p ^ 2 - partialZ ω p ^ 2)

theorem isGammaQuadratureOn_def (σ ω γ : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsGammaQuadratureOn σ ω γ D ↔
      ∀ p ∈ D,
        partialZ γ p =
            p.1 / (2 * wlpEta σ p ^ 2) *
              (partialRho (wlpEta σ) p * partialZ (wlpEta σ) p +
                partialRho ω p * partialZ ω p) ∧
          partialRho γ p =
            p.1 / (4 * wlpEta σ p ^ 2) *
              (partialRho (wlpEta σ) p ^ 2 - partialZ (wlpEta σ) p ^ 2 +
                partialRho ω p ^ 2 - partialZ ω p ^ 2) :=
  Iff.rfl

/-- Radial component of the $1$-form (`Eq. (14)`, `:180-182`) defining $q$. -/
def qOneFormRho (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / 4 * (partialRho σ p ^ 2 - partialZ σ p ^ 2) +
    p.1 / (4 * wlpEta σ p ^ 2) * (partialRho ω p ^ 2 - partialZ ω p ^ 2)

theorem qOneFormRho_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    qOneFormRho σ ω p =
      p.1 / 4 * (partialRho σ p ^ 2 - partialZ σ p ^ 2) +
        p.1 / (4 * wlpEta σ p ^ 2) * (partialRho ω p ^ 2 - partialZ ω p ^ 2) := by rfl

/-- Axial component of the $1$-form (`Eq. (14)`, `:180-182`) defining $q$. -/
def qOneFormZ (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / 2 * (partialZ σ p * partialRho σ p +
    partialZ ω p * partialRho ω p / wlpEta σ p ^ 2)

theorem qOneFormZ_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    qOneFormZ σ ω p =
      p.1 / 2 * (partialZ σ p * partialRho σ p +
        partialZ ω p * partialRho ω p / wlpEta σ p ^ 2) := by rfl

/-- Quadrature system (`Eq. (14)`, `:180-182`) for $q$ on $D$. -/
def IsQQuadratureOn (σ ω q : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, partialRho q p = qOneFormRho σ ω p ∧ partialZ q p = qOneFormZ σ ω p

theorem isQQuadratureOn_def (σ ω q : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsQQuadratureOn σ ω q D ↔
      ∀ p ∈ D, partialRho q p = qOneFormRho σ ω p ∧ partialZ q p = qOneFormZ σ ω p :=
  Iff.rfl

/-- First reduced Einstein equation `Eq. (9)` (`:156`) at $p$:
$\Delta \sigma = - e^{-2\sigma} \|\partial \omega\|^2 / \rho^4$. -/
def IsREE1At (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  axisymmetricLaplacian σ p =
    -(Real.exp (-2 * σ p) * (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4)

theorem isREE1At_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsREE1At σ ω p ↔
      axisymmetricLaplacian σ p =
        -(Real.exp (-2 * σ p) * (partialRho ω p ^ 2 + partialZ ω p ^ 2) / p.1 ^ 4) :=
  Iff.rfl

theorem isREE1At_iff_eta {σ ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    IsREE1At σ ω p ↔
      axisymmetricLaplacian σ p =
        -((partialRho ω p ^ 2 + partialZ ω p ^ 2) / wlpEta σ p ^ 2) := by
  rw [isREE1At_def, wlpEta_def]
  have h1 : Real.exp (-2 * σ p) = (Real.exp (σ p) ^ 2)⁻¹ := by
    rw [show -2 * σ p = -(2 * σ p) by ring, Real.exp_neg, two_mul, Real.exp_add, sq]
  rw [h1]
  have he : Real.exp (σ p) ≠ 0 := Real.exp_ne_zero _
  field_simp [hp, he]

/-- Second reduced Einstein equation `Eq. (10)` (`:158-159`) at $p$:
$\Delta \omega = \frac{4}{\rho} \partial_\rho \omega + 2 \nabla \omega \cdot \nabla \sigma$. -/
def IsREE2At (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop :=
  axisymmetricLaplacian ω p =
    4 * partialRho ω p / p.1 +
      2 * (partialRho ω p * partialRho σ p + partialZ ω p * partialZ σ p)

theorem isREE2At_def (σ ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    IsREE2At σ ω p ↔
      axisymmetricLaplacian ω p =
        4 * partialRho ω p / p.1 +
          2 * (partialRho ω p * partialRho σ p + partialZ ω p * partialZ σ p) :=
  Iff.rfl

/-- Reduced axisymmetric stationary vacuum Einstein system (`Eqs. (9)–(10)`)
on $D$. -/
def IsReducedEinsteinOn (σ ω : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ D, IsREE1At σ ω p ∧ IsREE2At σ ω p

theorem isReducedEinsteinOn_def (σ ω : ℝ × ℝ → ℝ) (D : Set (ℝ × ℝ)) :
    IsReducedEinsteinOn σ ω D ↔ ∀ p ∈ D, IsREE1At σ ω p ∧ IsREE2At σ ω p :=
  Iff.rfl

/-! #### Calculus helpers bridging `TauCeti.PDE` and `PlanarPartial` -/

private lemma partialRho_eq_fst (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialRho f p = partialFst f p := rfl

private lemma partialZ_eq_snd (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialZ f p = partialSnd f p := rfl

private lemma partialRho_eta {σ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hσ : ContDiffOn ℝ 1 σ D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialRho (wlpEta σ) p =
      wlpEta σ p * (2 / p.1 + partialRho σ p) ∧
      (p.1 ≠ 0 → partialZ (wlpEta σ) p = wlpEta σ p * partialZ σ p) := by
  have hd_fst : DifferentiableAt ℝ (fun r ↦ σ (r, p.2)) p.1 :=
    hσ.differentiableAt_fst hD le_rfl hp
  have hd_snd : DifferentiableAt ℝ (fun z ↦ σ (p.1, z)) p.2 :=
    hσ.differentiableAt_snd hD le_rfl hp
  have h1 : HasDerivAt (fun r ↦ r ^ 2 * Real.exp (σ (r, p.2)))
      ((2 * p.1) * Real.exp (σ p) + p.1 ^ 2 * (Real.exp (σ p) * partialRho σ p)) p.1 := by
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * p.1) p.1 := by
      simpa using (hasDerivAt_pow 2 p.1)
    have hexp : HasDerivAt (fun r ↦ Real.exp (σ (r, p.2)))
        (Real.exp (σ p) * partialRho σ p) p.1 := by
      simpa [mul_comm, partialRho_def] using hd_fst.hasDerivAt.exp
    exact hpow.mul hexp
  have h2 : HasDerivAt (fun z ↦ p.1 ^ 2 * Real.exp (σ (p.1, z)))
      (p.1 ^ 2 * (Real.exp (σ p) * partialZ σ p)) p.2 := by
    have hexp : HasDerivAt (fun z ↦ Real.exp (σ (p.1, z)))
        (Real.exp (σ p) * partialZ σ p) p.2 := by
      simpa [mul_comm, partialZ_def] using hd_snd.hasDerivAt.exp
    exact hexp.const_mul (p.1 ^ 2)
  refine ⟨?_, fun _ ↦ ?_⟩
  · by_cases hp0 : p.1 = 0
    · rw [partialRho_def, (show (fun r ↦ wlpEta σ (r, p.2)) =
        fun r ↦ r ^ 2 * Real.exp (σ (r, p.2)) from rfl), h1.deriv]
      simp [hp0, wlpEta_def]
    · rw [partialRho_def, (show (fun r ↦ wlpEta σ (r, p.2)) =
        fun r ↦ r ^ 2 * Real.exp (σ (r, p.2)) from rfl), h1.deriv, wlpEta_def]
      field_simp [hp0]
  · rw [partialZ_def, (show (fun z ↦ wlpEta σ (p.1, z)) =
      fun z ↦ p.1 ^ 2 * Real.exp (σ (p.1, z)) from rfl), h2.deriv, wlpEta_def]
    ring

private lemma contDiffOn_wlpEta {n : WithTop ℕ∞} {σ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hσ : ContDiffOn ℝ n σ D) : ContDiffOn ℝ n (wlpEta σ) D := by
  change ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.1 ^ 2 * Real.exp (σ p)) D
  exact (contDiffOn_fst.pow 2).mul (hσ.exp)

private lemma partialRho_inv_eta_sq {σ : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)}
    (hD : IsOpen D) (hDsub : D ⊆ meridionalHalfPlane) (hσ : ContDiffOn ℝ 1 σ D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialRho (fun q ↦ q.1 / wlpEta σ q ^ 2) p =
      p.1 / wlpEta σ p ^ 2 * (-3 / p.1 - 2 * partialRho σ p) ∧
    partialZ (fun q ↦ q.1 / wlpEta σ q ^ 2) p =
      p.1 / wlpEta σ p ^ 2 * (-2 * partialZ σ p) := by
  have hp0 : p.1 ≠ 0 := (hDsub hp).ne'
  have hfun : EqOn (fun q ↦ q.1 / wlpEta σ q ^ 2)
      (fun q ↦ (q.1 ^ 3)⁻¹ * Real.exp (-2 * σ q)) D := by
    intro q hq
    have hq0 : q.1 ≠ 0 := (hDsub hq).ne'
    dsimp only
    have hexp2 : Real.exp (2 * σ q) = Real.exp (σ q) ^ 2 := by
      rw [two_mul, Real.exp_add, sq]
    rw [wlpEta_def, show -2 * σ q = -(2 * σ q) by ring, Real.exp_neg, hexp2]
    field_simp [hq0, Real.exp_ne_zero (σ q)]
  rw [partialRho_congr_open hD hfun hp, partialZ_congr_open hD hfun hp]
  have hd_fst : DifferentiableAt ℝ (fun r ↦ σ (r, p.2)) p.1 :=
    hσ.differentiableAt_fst hD le_rfl hp
  have hd_snd : DifferentiableAt ℝ (fun z ↦ σ (p.1, z)) p.2 :=
    hσ.differentiableAt_snd hD le_rfl hp
  have hr : HasDerivAt (fun r ↦ (r ^ 3)⁻¹ * Real.exp (-2 * σ (r, p.2)))
      ((-3 * p.1 ^ 2 / (p.1 ^ 3) ^ 2) * Real.exp (-2 * σ p) +
        (p.1 ^ 3)⁻¹ * (Real.exp (-2 * σ p) * (-2 * partialRho σ p))) p.1 := by
    have hpow : HasDerivAt (fun r : ℝ ↦ (r ^ 3)⁻¹) (-3 * p.1 ^ 2 / (p.1 ^ 3) ^ 2) p.1 := by
      have hp3 : HasDerivAt (fun r : ℝ ↦ r ^ 3) (3 * p.1 ^ 2) p.1 := by
        simpa using (hasDerivAt_pow 3 p.1)
      convert hp3.inv (pow_ne_zero 3 hp0) using 1; ring
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * σ (r, p.2)))
        (Real.exp (-2 * σ p) * (-2 * partialRho σ p)) p.1 := by
      have harg : HasDerivAt (fun r ↦ -2 * σ (r, p.2)) (-2 * partialRho σ p) p.1 := by
        simpa [partialRho_def] using hd_fst.hasDerivAt.const_mul (-2 : ℝ)
      simpa [mul_comm] using harg.exp
    exact hpow.mul hexp
  have hz : HasDerivAt (fun z ↦ (p.1 ^ 3)⁻¹ * Real.exp (-2 * σ (p.1, z)))
      ((p.1 ^ 3)⁻¹ * (Real.exp (-2 * σ p) * (-2 * partialZ σ p))) p.2 := by
    have harg : HasDerivAt (fun z ↦ -2 * σ (p.1, z)) (-2 * partialZ σ p) p.2 := by
      simpa [partialZ_def] using hd_snd.hasDerivAt.const_mul (-2 : ℝ)
    have hexp : HasDerivAt (fun z ↦ Real.exp (-2 * σ (p.1, z)))
        (Real.exp (-2 * σ p) * (-2 * partialZ σ p)) p.2 := by
      simpa [mul_comm] using harg.exp
    exact hexp.const_mul (p.1 ^ 3)⁻¹
  have hexp_eq : Real.exp (-2 * σ p) = (Real.exp (σ p) ^ 2)⁻¹ := by
    rw [show -2 * σ p = -(2 * σ p) by ring, Real.exp_neg, two_mul, Real.exp_add, sq]
  have he : Real.exp (σ p) ≠ 0 := Real.exp_ne_zero _
  refine ⟨?_, ?_⟩
  · rw [partialRho_def, hr.deriv, hexp_eq, wlpEta_def]
    field_simp [hp0, he]; ring
  · rw [partialZ_def, hz.deriv, hexp_eq, wlpEta_def]
    field_simp [hp0, he]

/-- Integrability of `Eq. (7)` (`∂_ρ (ρ ω_ρ / η²) = ∂_z (-ρ ω_z / η²)`) on an open
domain `D ⊆ meridionalHalfPlane` is equivalent to `Eq. (10)`. -/
theorem isOmegaQuadrature_integrable_iff
    {σ ω : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDsub : D ⊆ meridionalHalfPlane)
    (hσ : ContDiffOn ℝ 1 σ D) (hω : ContDiffOn ℝ 2 ω D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialRho (fun q ↦ q.1 * partialRho ω q / wlpEta σ q ^ 2) p =
        partialZ (fun q ↦ -(q.1 * partialZ ω q / wlpEta σ q ^ 2)) p ↔
      IsREE2At σ ω p := by
  have hp0 : p.1 ≠ 0 := (hDsub hp).ne'
  have hη_ne : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp0
  have hω_cd1 : ContDiffOn ℝ 1 (partialRho ω) D := by
    change ContDiffOn ℝ 1 (_root_.partialFst ω) D
    exact hω.partialFst hD
  have hω_cd1z : ContDiffOn ℝ 1 (partialZ ω) D := by
    change ContDiffOn ℝ 1 (_root_.partialSnd ω) D
    exact hω.partialSnd hD
  have hw_cd : ContDiffOn ℝ 1 (fun q ↦ q.1 / wlpEta σ q ^ 2) D :=
    contDiffOn_fst.div ((contDiffOn_wlpEta hσ).pow 2)
      fun q hq ↦ pow_ne_zero 2 (wlpEta_ne_zero (hDsub hq).ne')
  have hd_w_rho : DifferentiableAt ℝ (fun r ↦ r / wlpEta σ (r, p.2) ^ 2) p.1 :=
    hw_cd.differentiableAt_fst hD le_rfl hp
  have hd_w_z : DifferentiableAt ℝ (fun z ↦ p.1 / wlpEta σ (p.1, z) ^ 2) p.2 :=
    hw_cd.differentiableAt_snd hD le_rfl hp
  have hd_ωr_rho : DifferentiableAt ℝ (fun r ↦ partialRho ω (r, p.2)) p.1 :=
    hω_cd1.differentiableAt_fst hD le_rfl hp
  have hd_ωz_z : DifferentiableAt ℝ (fun z ↦ partialZ ω (p.1, z)) p.2 :=
    hω_cd1z.differentiableAt_snd hD le_rfl hp
  have ⟨hw_rho, hw_z⟩ := partialRho_inv_eta_sq hD hDsub hσ hp
  have hlhs : partialRho (fun q ↦ q.1 * partialRho ω q / wlpEta σ q ^ 2) p =
      p.1 / wlpEta σ p ^ 2 *
        (partialRho (partialRho ω) p - 3 * partialRho ω p / p.1 -
          2 * partialRho ω p * partialRho σ p) := by
    have hrew : (fun q ↦ q.1 * partialRho ω q / wlpEta σ q ^ 2) =
        fun q ↦ (q.1 / wlpEta σ q ^ 2) * partialRho ω q := by
      ext q; ring
    rw [hrew, partialRho_eq_fst, partialFst_mul hd_w_rho hd_ωr_rho,
      ← partialRho_eq_fst, ← partialRho_eq_fst, hw_rho]
    field_simp [hp0, hη_ne]; ring
  have hrhs : partialZ (fun q ↦ -(q.1 * partialZ ω q / wlpEta σ q ^ 2)) p =
      -(p.1 / wlpEta σ p ^ 2 *
        (partialZ (partialZ ω) p - 2 * partialZ ω p * partialZ σ p)) := by
    have hrew : (fun q ↦ -(q.1 * partialZ ω q / wlpEta σ q ^ 2)) =
        fun q ↦ -((q.1 / wlpEta σ q ^ 2) * partialZ ω q) := by
      ext q; ring
    rw [hrew, partialZ_eq_snd, partialSnd_neg, partialSnd_mul hd_w_z hd_ωz_z,
      ← partialZ_eq_snd, ← partialZ_eq_snd, hw_z]
    field_simp [hp0, hη_ne]; ring
  rw [hlhs, hrhs, isREE2At_def, axisymmetricLaplacian_def]
  have hfac : p.1 / wlpEta σ p ^ 2 ≠ 0 := div_ne_zero hp0 (pow_ne_zero 2 hη_ne)
  constructor
  · intro h
    have h' : partialRho (partialRho ω) p - 3 * partialRho ω p / p.1 -
        2 * partialRho ω p * partialRho σ p =
        -(partialZ (partialZ ω) p - 2 * partialZ ω p * partialZ σ p) := by
      have := mul_left_cancel₀ hfac (by linarith : p.1 / wlpEta σ p ^ 2 *
        (partialRho (partialRho ω) p - 3 * partialRho ω p / p.1 -
          2 * partialRho ω p * partialRho σ p) =
        p.1 / wlpEta σ p ^ 2 *
          (-(partialZ (partialZ ω) p - 2 * partialZ ω p * partialZ σ p)))
      exact this
    linarith [show 4 * partialRho ω p / p.1 - partialRho ω p / p.1 =
      3 * partialRho ω p / p.1 by ring]
  · intro h
    have h' : partialRho (partialRho ω) p - 3 * partialRho ω p / p.1 -
        2 * partialRho ω p * partialRho σ p =
        -(partialZ (partialZ ω) p - 2 * partialZ ω p * partialZ σ p) := by
      linarith [show 4 * partialRho ω p / p.1 - partialRho ω p / p.1 =
        3 * partialRho ω p / p.1 by ring]
    rw [h']; ring

/-- Equivalence between `Eq. (8)` (`:148-150`) for `γ = wlpGamma q σ` and `Eq. (14)` for `q` on
an open domain `D ⊆ meridionalHalfPlane`. -/
theorem isGammaQuadrature_iff_isQQuadrature
    {σ ω q : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDsub : D ⊆ meridionalHalfPlane)
    (hσ : ContDiffOn ℝ 1 σ D) (hq : ContDiffOn ℝ 1 q D) :
    IsGammaQuadratureOn σ ω (wlpGamma q σ) D ↔ IsQQuadratureOn σ ω q D := by
  have hmain : ∀ p ∈ D,
      partialZ (wlpGamma q σ) p = partialZ q p + partialZ σ p ∧
      partialRho (wlpGamma q σ) p = partialRho q p + 1 / p.1 + partialRho σ p := by
    intro p hp
    have hp0 : 0 < p.1 := hDsub hp
    have hq_fst := hq.differentiableAt_fst hD le_rfl hp
    have hq_snd := hq.differentiableAt_snd hD le_rfl hp
    have hσ_fst := hσ.differentiableAt_fst hD le_rfl hp
    have hσ_snd := hσ.differentiableAt_snd hD le_rfl hp
    have hlog_fst : HasDerivAt (fun r ↦ Real.log r) p.1⁻¹ p.1 := Real.hasDerivAt_log hp0.ne'
    have hρ : HasDerivAt (fun r ↦ q (r, p.2) + Real.log r + σ (r, p.2))
        (partialRho q p + 1 / p.1 + partialRho σ p) p.1 := by
      simpa [one_div, partialRho_def] using
        ((hq_fst.hasDerivAt.fun_add hlog_fst).fun_add hσ_fst.hasDerivAt)
    have hz : HasDerivAt (fun z ↦ q (p.1, z) + Real.log p.1 + σ (p.1, z))
        (partialZ q p + partialZ σ p) p.2 := by
      simpa [partialZ_def] using
        ((hq_snd.hasDerivAt.fun_add (hasDerivAt_const p.2 (Real.log p.1))).fun_add
          hσ_snd.hasDerivAt)
    exact ⟨hz.deriv, hρ.deriv⟩
  constructor <;> intro H p hp
  · have hp0 : 0 < p.1 := hDsub hp
    have hη_ne : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp0.ne'
    obtain ⟨hzg, hρg⟩ := H p hp
    obtain ⟨hzs, hρs⟩ := hmain p hp
    obtain ⟨hηρ, hηz⟩ := partialRho_eta hD hσ hp
    rw [hηz hp0.ne'] at hzg hρg
    rw [hηρ] at hzg hρg
    rw [hzs] at hzg
    rw [hρs] at hρg
    rw [qOneFormZ_def, qOneFormRho_def]
    have hp_ne : p.1 ≠ 0 := hp0.ne'
    constructor
    · field_simp [hp_ne, hη_ne] at hρg ⊢
      have hmul : p.1 * (partialRho q p * 4 * wlpEta σ p ^ 2) =
          p.1 * (p.1 * (wlpEta σ p ^ 2 * (partialRho σ p ^ 2 - partialZ σ p ^ 2) +
            (partialRho ω p ^ 2 - partialZ ω p ^ 2))) := by
        linear_combination hρg
      exact mul_left_cancel₀ hp_ne hmul
    · field_simp [hp_ne, hη_ne] at hzg ⊢
      linear_combination hzg
  · have hp0 : 0 < p.1 := hDsub hp
    have hη_ne : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp0.ne'
    obtain ⟨hρq, hzq⟩ := H p hp
    obtain ⟨hzs, hρs⟩ := hmain p hp
    obtain ⟨hηρ, hηz⟩ := partialRho_eta hD hσ hp
    rw [hηz hp0.ne', hηρ, hzs, hρs, hρq, hzq, qOneFormRho_def, qOneFormZ_def]
    have hp_ne : p.1 ≠ 0 := hp0.ne'
    constructor
    · field_simp [hp_ne, hη_ne]; ring
    · field_simp [hp_ne, hη_ne]; ring

/-- Closedness of the $q$ $1$-form (`Eq. (14)`, `:180-182`) on an open domain
`D ⊆ meridionalHalfPlane`: if `(σ, ω)` is `C²` and solves `Eq. (9)` and `Eq. (10)`, then
`∂_z (qOneFormRho σ ω) = ∂_ρ (qOneFormZ σ ω)`. -/
theorem qOneForm_closed_of_isReducedEinstein
    {σ ω : ℝ × ℝ → ℝ} {D : Set (ℝ × ℝ)} (hD : IsOpen D) (hDsub : D ⊆ meridionalHalfPlane)
    (hσ : ContDiffOn ℝ 2 σ D) (hω : ContDiffOn ℝ 2 ω D)
    (hree : IsReducedEinsteinOn σ ω D) {p : ℝ × ℝ} (hp : p ∈ D) :
    partialZ (qOneFormRho σ ω) p = partialRho (qOneFormZ σ ω) p := by
  have hp0 : p.1 ≠ 0 := (hDsub hp).ne'
  have hη_ne : wlpEta σ p ≠ 0 := wlpEta_ne_zero hp0
  have hσ_cd1 : ContDiffOn ℝ 1 σ D := hσ.of_le (by norm_num)
  have hσρ_cd : ContDiffOn ℝ 1 (partialRho σ) D := by
    change ContDiffOn ℝ 1 (_root_.partialFst σ) D; exact hσ.partialFst hD
  have hσz_cd : ContDiffOn ℝ 1 (partialZ σ) D := by
    change ContDiffOn ℝ 1 (_root_.partialSnd σ) D; exact hσ.partialSnd hD
  have hωρ_cd : ContDiffOn ℝ 1 (partialRho ω) D := by
    change ContDiffOn ℝ 1 (_root_.partialFst ω) D; exact hω.partialFst hD
  have hωz_cd : ContDiffOn ℝ 1 (partialZ ω) D := by
    change ContDiffOn ℝ 1 (_root_.partialSnd ω) D; exact hω.partialSnd hD
  have hw_cd : ContDiffOn ℝ 1 (fun q ↦ q.1 / wlpEta σ q ^ 2) D :=
    contDiffOn_fst.div ((contDiffOn_wlpEta hσ_cd1).pow 2)
      fun q hq ↦ pow_ne_zero 2 (wlpEta_ne_zero (hDsub hq).ne')
  have hσ_mix : partialZ (partialRho σ) p = partialRho (partialZ σ) p := by
    change partialSnd (_root_.partialFst σ) p = _root_.partialFst (_root_.partialSnd σ) p
    exact (partialFst_partialSnd_eq_partialSnd_partialFst hD hσ hp).symm
  have hω_mix : partialZ (partialRho ω) p = partialRho (partialZ ω) p := by
    change partialSnd (_root_.partialFst ω) p = _root_.partialFst (_root_.partialSnd ω) p
    exact (partialFst_partialSnd_eq_partialSnd_partialFst hD hω hp).symm
  have dσρ_z := hσρ_cd.differentiableAt_snd hD le_rfl hp
  have dσz_z := hσz_cd.differentiableAt_snd hD le_rfl hp
  have dσρ_ρ := hσρ_cd.differentiableAt_fst hD le_rfl hp
  have dσz_ρ := hσz_cd.differentiableAt_fst hD le_rfl hp
  have dωρ_z := hωρ_cd.differentiableAt_snd hD le_rfl hp
  have dωz_z := hωz_cd.differentiableAt_snd hD le_rfl hp
  have dωρ_ρ := hωρ_cd.differentiableAt_fst hD le_rfl hp
  have dωz_ρ := hωz_cd.differentiableAt_fst hD le_rfl hp
  have dw_z := hw_cd.differentiableAt_snd hD le_rfl hp
  have dw_ρ := hw_cd.differentiableAt_fst hD le_rfl hp
  have ⟨hw_ρ, hw_z⟩ := partialRho_inv_eta_sq hD hDsub hσ_cd1 hp
  have hd_w_z : partialZ (fun q ↦ (q.1 / (4 * wlpEta σ q ^ 2)) *
      (partialRho ω q ^ 2 - partialZ ω q ^ 2)) p =
      (1 / 4 : ℝ) * ((p.1 / wlpEta σ p ^ 2 * (-2 * partialZ σ p)) *
        (partialRho ω p ^ 2 - partialZ ω p ^ 2) +
        (p.1 / wlpEta σ p ^ 2) * (2 * partialRho ω p * partialZ (partialRho ω) p -
          2 * partialZ ω p * partialZ (partialZ ω) p)) := by
    have hrew : (fun q ↦ (q.1 / (4 * wlpEta σ q ^ 2)) * (partialRho ω q ^ 2 - partialZ ω q ^ 2)) =
        fun q ↦ (1 / 4 : ℝ) •
          ((q.1 / wlpEta σ q ^ 2) * (partialRho ω q ^ 2 - partialZ ω q ^ 2)) := by
      ext q; simp [smul_eq_mul]; ring
    rw [hrew, partialZ_eq_snd, partialSnd_const_smul, smul_eq_mul,
      partialSnd_mul dw_z ((dωρ_z.fun_pow 2).fun_sub (dωz_z.fun_pow 2)),
      partialSnd_sub (dωρ_z.fun_pow 2) (dωz_z.fun_pow 2),
      partialSnd_pow 2 dωρ_z, partialSnd_pow 2 dωz_z]
    simp only [Nat.add_one_sub_one, pow_one, ← partialZ_eq_snd]
    rw [hw_z]
    ring
  have hd_σ_z : partialZ (fun q ↦ (q.1 / 4) * (partialRho σ q ^ 2 - partialZ σ q ^ 2)) p =
      (p.1 / 4) * (2 * partialRho σ p * partialZ (partialRho σ) p -
        2 * partialZ σ p * partialZ (partialZ σ) p) := by
    have hfst : DifferentiableAt ℝ (fun _ : ℝ ↦ p.1 / 4) p.2 := differentiableAt_const _
    have h0 : partialZ (fun q : ℝ × ℝ ↦ q.1 / 4) p = 0 := by rw [partialZ_def]; simp
    rw [partialZ_eq_snd, partialSnd_mul hfst ((dσρ_z.fun_pow 2).fun_sub (dσz_z.fun_pow 2)),
      partialSnd_sub (dσρ_z.fun_pow 2) (dσz_z.fun_pow 2),
      partialSnd_pow 2 dσρ_z, partialSnd_pow 2 dσz_z]
    simp only [Nat.add_one_sub_one, pow_one, ← partialZ_eq_snd, h0, zero_mul, zero_add]
    ring
  have hd_qρ_z : partialZ (qOneFormRho σ ω) p =
      (p.1 / 4) * (2 * partialRho σ p * partialZ (partialRho σ) p -
        2 * partialZ σ p * partialZ (partialZ σ) p) +
      (1 / 4 : ℝ) * ((p.1 / wlpEta σ p ^ 2 * (-2 * partialZ σ p)) *
        (partialRho ω p ^ 2 - partialZ ω p ^ 2) +
        (p.1 / wlpEta σ p ^ 2) * (2 * partialRho ω p * partialZ (partialRho ω) p -
          2 * partialZ ω p * partialZ (partialZ ω) p)) := by
    have hrew : qOneFormRho σ ω = fun q ↦
        (q.1 / 4) * (partialRho σ q ^ 2 - partialZ σ q ^ 2) +
        (q.1 / (4 * wlpEta σ q ^ 2)) * (partialRho ω q ^ 2 - partialZ ω q ^ 2) := by
      ext q; exact qOneFormRho_def σ ω q
    have ha : DifferentiableAt ℝ (fun z ↦ (p.1 / 4) *
        (partialRho σ (p.1, z) ^ 2 - partialZ σ (p.1, z) ^ 2)) p.2 :=
      ((dσρ_z.fun_pow 2).fun_sub (dσz_z.fun_pow 2)).const_mul (p.1 / 4)
    have hb : DifferentiableAt ℝ (fun z ↦ (p.1 / (4 * wlpEta σ (p.1, z) ^ 2)) *
        (partialRho ω (p.1, z) ^ 2 - partialZ ω (p.1, z) ^ 2)) p.2 := by
      have h1 : DifferentiableAt ℝ (fun z ↦ (p.1 / wlpEta σ (p.1, z) ^ 2) / 4) p.2 :=
        dw_z.div_const 4
      have h2 := h1.fun_mul ((dωρ_z.fun_pow 2).fun_sub (dωz_z.fun_pow 2))
      have hfun : (fun z ↦ (p.1 / (4 * wlpEta σ (p.1, z) ^ 2)) *
          (partialRho ω (p.1, z) ^ 2 - partialZ ω (p.1, z) ^ 2)) =
          fun z ↦ (p.1 / wlpEta σ (p.1, z) ^ 2) / 4 *
            (partialRho ω (p.1, z) ^ 2 - partialZ ω (p.1, z) ^ 2) := by
        ext z; ring
      rw [hfun]; exact h2
    rw [hrew, partialZ_eq_snd, partialSnd_add ha hb,
      ← partialZ_eq_snd, ← partialZ_eq_snd, hd_σ_z, hd_w_z]
  have hd_σz_ρ : partialRho (fun q ↦ (q.1 / 2) * (partialZ σ q * partialRho σ q)) p =
      (1 / 2 : ℝ) * (partialZ σ p * partialRho σ p) +
      (p.1 / 2) * (partialRho (partialZ σ) p * partialRho σ p +
        partialZ σ p * partialRho (partialRho σ) p) := by
    have hfst : DifferentiableAt ℝ (fun r ↦ r / 2) p.1 :=
      (differentiableAt_id).div_const 2
    have hmul : DifferentiableAt ℝ (fun r ↦ partialZ σ (r, p.2) * partialRho σ (r, p.2)) p.1 :=
      dσz_ρ.fun_mul dσρ_ρ
    have hd12 : partialFst (fun q : ℝ × ℝ ↦ q.1 / 2) p = 1 / 2 := by
      rw [partialFst_def]; simp
    rw [partialRho_eq_fst, partialFst_mul hfst hmul,
      partialFst_mul dσz_ρ dσρ_ρ, hd12, ← partialRho_eq_fst, ← partialRho_eq_fst]
  have hd_ωz_ρ : partialRho (fun q ↦ (q.1 / (2 * wlpEta σ q ^ 2)) *
      (partialZ ω q * partialRho ω q)) p =
      (1 / 2 : ℝ) * ((p.1 / wlpEta σ p ^ 2 * (-3 / p.1 - 2 * partialRho σ p)) *
        (partialZ ω p * partialRho ω p) +
        (p.1 / wlpEta σ p ^ 2) * (partialRho (partialZ ω) p * partialRho ω p +
          partialZ ω p * partialRho (partialRho ω) p)) := by
    have hrew : (fun q ↦ (q.1 / (2 * wlpEta σ q ^ 2)) * (partialZ ω q * partialRho ω q)) =
        fun q ↦ (1 / 2 : ℝ) • ((q.1 / wlpEta σ q ^ 2) * (partialZ ω q * partialRho ω q)) := by
      ext q; simp [smul_eq_mul]; ring
    rw [hrew, partialRho_eq_fst, partialFst_const_smul, smul_eq_mul,
      partialFst_mul dw_ρ (dωz_ρ.fun_mul dωρ_ρ), partialFst_mul dωz_ρ dωρ_ρ,
      ← partialRho_eq_fst, ← partialRho_eq_fst, ← partialRho_eq_fst, hw_ρ]
  have hd_qz_ρ : partialRho (qOneFormZ σ ω) p =
      (1 / 2 : ℝ) * (partialZ σ p * partialRho σ p) +
      (p.1 / 2) * (partialRho (partialZ σ) p * partialRho σ p +
        partialZ σ p * partialRho (partialRho σ) p) +
      (1 / 2 : ℝ) * ((p.1 / wlpEta σ p ^ 2 * (-3 / p.1 - 2 * partialRho σ p)) *
        (partialZ ω p * partialRho ω p) +
        (p.1 / wlpEta σ p ^ 2) * (partialRho (partialZ ω) p * partialRho ω p +
          partialZ ω p * partialRho (partialRho ω) p)) := by
    have hrew : qOneFormZ σ ω = fun q ↦
        (q.1 / 2) * (partialZ σ q * partialRho σ q) +
        (q.1 / (2 * wlpEta σ q ^ 2)) * (partialZ ω q * partialRho ω q) := by
      ext q; rw [qOneFormZ_def]; ring
    have ha : DifferentiableAt ℝ (fun r ↦ (r / 2) *
        (partialZ σ (r, p.2) * partialRho σ (r, p.2))) p.1 :=
      ((differentiableAt_id).div_const 2).fun_mul (dσz_ρ.fun_mul dσρ_ρ)
    have hb : DifferentiableAt ℝ (fun r ↦ (r / (2 * wlpEta σ (r, p.2) ^ 2)) *
        (partialZ ω (r, p.2) * partialRho ω (r, p.2))) p.1 := by
      have h1 : DifferentiableAt ℝ (fun r ↦ (r / wlpEta σ (r, p.2) ^ 2) / 2) p.1 :=
        dw_ρ.div_const 2
      have h2 := h1.fun_mul (dωz_ρ.fun_mul dωρ_ρ)
      have hfun : (fun r ↦ (r / (2 * wlpEta σ (r, p.2) ^ 2)) *
          (partialZ ω (r, p.2) * partialRho ω (r, p.2))) =
          fun r ↦ (r / wlpEta σ (r, p.2) ^ 2) / 2 *
            (partialZ ω (r, p.2) * partialRho ω (r, p.2)) := by
        ext r; ring
      rw [hfun]; exact h2
    rw [hrew, partialRho_eq_fst, partialFst_add ha hb,
      ← partialRho_eq_fst, ← partialRho_eq_fst, hd_σz_ρ, hd_ωz_ρ]
  obtain ⟨hree1, hree2⟩ := hree p hp
  rw [isREE1At_iff_eta hp0, axisymmetricLaplacian_def] at hree1
  rw [isREE2At_def, axisymmetricLaplacian_def] at hree2
  rw [hd_qρ_z, hd_qz_ρ, hσ_mix, hω_mix]
  have hσzz : partialZ (partialZ σ) p =
      -(partialRho (partialRho σ) p + partialRho σ p / p.1 +
        (partialRho ω p ^ 2 + partialZ ω p ^ 2) / wlpEta σ p ^ 2) := by
    linarith
  have hωzz : partialZ (partialZ ω) p =
      -(partialRho (partialRho ω) p + partialRho ω p / p.1) +
      4 * partialRho ω p / p.1 +
      2 * (partialRho ω p * partialRho σ p + partialZ ω p * partialZ σ p) := by
    linarith
  rw [hσzz, hωzz]
  field_simp [hp0, hη_ne]
  ring

end QuadraturesAndREE

/-! ### 3. Axis Regularity Limit and Horizon Lapse Behavior -/

section AxisAndHorizon

private lemma sqrt_wlpEta_eq {σ : ℝ × ℝ → ℝ} {ρ z : ℝ} (hρ : 0 ≤ ρ) :
    Real.sqrt (wlpEta σ (ρ, z)) = ρ * Real.exp (σ (ρ, z) / 2) := by
  rw [wlpEta_apply, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ]
  congr 1
  rw [← Real.sqrt_sq (Real.exp_pos (σ (ρ, z) / 2)).le, sq, ← Real.exp_add, add_halves]

private lemma tendsto_integral_div_self_of_continuousWithinAt
    {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Ici (0 : ℝ)) 0)
    (hf_int : ∀ᶠ ρ₀ in 𝓝[>] (0 : ℝ), IntervalIntegrable f volume 0 ρ₀) :
    Tendsto (fun ρ₀ : ℝ ↦ (∫ ρ in (0 : ℝ)..ρ₀, f ρ) / ρ₀) (𝓝[>] 0) (𝓝 (f 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto ε hε
  obtain ⟨δ', hδ', hI⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hf_int)
  refine ⟨min δ δ', lt_min hδ hδ', fun ρ₀ hρ₀_pos hρ₀_dist ↦ ?_⟩
  rw [mem_Ioi] at hρ₀_pos
  have hρ₀_lt_δ : ρ₀ < δ := by
    have := hρ₀_dist.trans_le (min_le_left _ _)
    simpa [Real.dist_eq, abs_of_pos hρ₀_pos] using this
  have hρ₀_lt_δ' : ρ₀ < δ' := by
    have := hρ₀_dist.trans_le (min_le_right _ _)
    simpa [Real.dist_eq, abs_of_pos hρ₀_pos] using this
  have hint : IntervalIntegrable f volume 0 ρ₀ :=
    hI (by simpa [Real.dist_eq, abs_of_pos hρ₀_pos] using hρ₀_lt_δ') hρ₀_pos
  have hdiff_int : IntervalIntegrable (fun ρ ↦ f ρ - f 0) volume 0 ρ₀ :=
    hint.sub intervalIntegrable_const
  have hsub : (∫ ρ in (0 : ℝ)..ρ₀, f ρ) / ρ₀ - f 0 =
      (∫ ρ in (0 : ℝ)..ρ₀, (f ρ - f 0)) / ρ₀ := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hρ₀_pos.ne']
  rw [Real.dist_eq, hsub, abs_div, abs_of_pos hρ₀_pos, div_lt_iff₀ hρ₀_pos]
  have hbd : ∀ ρ ∈ Ioc (0 : ℝ) ρ₀, ‖f ρ - f 0‖ ≤ ε := by
    intro ρ hρ
    have hρ_mem : ρ ∈ Ici (0 : ℝ) := le_of_lt hρ.1
    have hρ_dist : dist ρ 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hρ.1] using hρ.2.trans_lt hρ₀_lt_δ
    exact (hclose hρ_mem hρ_dist).le
  have hstrict : ‖∫ ρ in (0 : ℝ)..ρ₀, (f ρ - f 0)‖ < ε * ρ₀ := by
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨δ₂, hδ₂, hclose₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hf.tendsto (ε / 2) hε2
    have hm_le : min (ρ₀ / 2) (δ₂ / 2) ≤ ρ₀ := (min_le_left _ _).trans (half_le_self hρ₀_pos.le)
    have hm_pos : 0 < min (ρ₀ / 2) (δ₂ / 2) := lt_min (half_pos hρ₀_pos) (half_pos hδ₂)
    have hm_lt_δ₂ : min (ρ₀ / 2) (δ₂ / 2) < δ₂ := (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    set c := min (ρ₀ / 2) (δ₂ / 2)
    have hs1 : IntervalIntegrable (fun ρ ↦ f ρ - f 0) volume 0 c :=
      hdiff_int.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hm_pos.le, hm_le⟩)))
    have hs2 : IntervalIntegrable (fun ρ ↦ f ρ - f 0) volume c ρ₀ :=
      hdiff_int.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hm_pos.le, hm_le⟩)))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hs1 hs2
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := c)
      (f := fun ρ ↦ f ρ - f 0) (C := ε / 2) fun ρ hρ ↦ by
        rw [uIoc_of_le hm_pos.le] at hρ
        have hd : dist ρ 0 < δ₂ := by
          simpa [Real.dist_eq, abs_of_pos hρ.1] using hρ.2.trans_lt hm_lt_δ₂
        exact (hclose₂ hρ.1.le hd).le
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := ρ₀)
      (f := fun ρ ↦ f ρ - f 0) (C := ε) fun ρ hρ ↦ by
        rw [uIoc_of_le hm_le] at hρ
        exact hbd ρ ⟨hm_pos.trans hρ.1, hρ.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hm_pos.le] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at h2
    have htri : |∫ ρ in (0 : ℝ)..ρ₀, (f ρ - f 0)| ≤
        |∫ ρ in (0 : ℝ)..c, (f ρ - f 0)| + |∫ ρ in c..ρ₀, (f ρ - f 0)| := by
      rw [← hadd]; exact abs_add_le _ _
    rw [Real.norm_eq_abs]
    linarith [mul_pos hε2 hm_pos]
  simpa [Real.norm_eq_abs] using hstrict

/-- **Axis Regularity Limit** (`:173–187`): for any $z$ where $\sigma(\cdot, z)$ and $q(\cdot, z)$
are continuous from the right at $\rho = 0$ (and locally integrable on $[0, \rho_0]$), the axis
regularity ratio $\sqrt{\eta(\rho_0, z)} / \int_0^{\rho_0} e^{u(\rho, z)}\,d\rho$ converges as
$\rho_0 \to 0^+$ to $e^{-q(0, z)}$, hence equals $1$ if and only if $q(0, z) = 0$. -/
theorem tendsto_axis_regularity_iff {σ q : ℝ × ℝ → ℝ} {z : ℝ}
    (hσ : ContinuousWithinAt (fun ρ ↦ σ (ρ, z)) (Ici 0) 0)
    (hq : ContinuousWithinAt (fun ρ ↦ q (ρ, z)) (Ici 0) 0)
    (hint : ∀ᶠ ρ₀ in 𝓝[>] (0 : ℝ),
      IntervalIntegrable (fun ρ ↦ Real.exp (wlpU q σ (ρ, z))) volume 0 ρ₀) :
    Tendsto (fun ρ₀ ↦ Real.sqrt (wlpEta σ (ρ₀, z)) /
        ∫ ρ in (0 : ℝ)..ρ₀, Real.exp (wlpU q σ (ρ, z))) (𝓝[>] 0) (𝓝 1) ↔
      q (0, z) = 0 := by
  have hu : ContinuousWithinAt (fun ρ ↦ Real.exp (wlpU q σ (ρ, z))) (Ici 0) 0 :=
    Real.continuous_exp.continuousWithinAt.comp (hq.add (hσ.div_const 2)) (mapsTo_univ _ _)
  have hden : Tendsto (fun ρ₀ ↦ (∫ ρ in (0 : ℝ)..ρ₀, Real.exp (wlpU q σ (ρ, z))) / ρ₀)
      (𝓝[>] 0) (𝓝 (Real.exp (wlpU q σ (0, z)))) :=
    tendsto_integral_div_self_of_continuousWithinAt hu hint
  have hnum : Tendsto (fun ρ₀ ↦ Real.sqrt (wlpEta σ (ρ₀, z)) / ρ₀)
      (𝓝[>] 0) (𝓝 (Real.exp (σ (0, z) / 2))) := by
    have hev : (fun ρ₀ ↦ Real.sqrt (wlpEta σ (ρ₀, z)) / ρ₀) =ᶠ[𝓝[>] 0]
        fun ρ₀ ↦ Real.exp (σ (ρ₀, z) / 2) := by
      filter_upwards [self_mem_nhdsWithin] with ρ₀ hρ₀
      rw [mem_Ioi] at hρ₀
      rw [sqrt_wlpEta_eq hρ₀.le]
      field_simp [hρ₀.ne']
    rw [tendsto_congr' hev]
    exact (Real.continuous_exp.continuousWithinAt.comp (hσ.div_const 2)
      (mapsTo_univ _ _)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hlim : Tendsto (fun ρ₀ ↦ Real.sqrt (wlpEta σ (ρ₀, z)) /
      ∫ ρ in (0 : ℝ)..ρ₀, Real.exp (wlpU q σ (ρ, z)))
      (𝓝[>] 0) (𝓝 (Real.exp (-q (0, z)))) := by
    have hdiv := hnum.div hden (Real.exp_ne_zero _)
    have heq : (fun ρ₀ ↦ (Real.sqrt (wlpEta σ (ρ₀, z)) / ρ₀) /
        ((∫ ρ in (0 : ℝ)..ρ₀, Real.exp (wlpU q σ (ρ, z))) / ρ₀)) =ᶠ[𝓝[>] 0]
        fun ρ₀ ↦ Real.sqrt (wlpEta σ (ρ₀, z)) /
          ∫ ρ in (0 : ℝ)..ρ₀, Real.exp (wlpU q σ (ρ, z)) := by
      filter_upwards [self_mem_nhdsWithin] with ρ₀ hρ₀
      rw [mem_Ioi] at hρ₀
      field_simp [hρ₀.ne']
    have hexp_eq : Real.exp (σ (0, z) / 2) / Real.exp (wlpU q σ (0, z)) = Real.exp (-q (0, z)) := by
      rw [wlpU_def, ← Real.exp_sub]
      congr 1; ring
    rw [hexp_eq] at hdiv
    exact hdiv.congr' heq
  constructor
  · intro h1
    have heq := tendsto_nhds_unique hlim h1
    rw [Real.exp_eq_one_iff] at heq
    linarith
  · intro hq0
    simpa [hq0] using hlim

/-- Horizon regularity characterization (`:274–279`, `:427`): if `σ(ρ, z) = -2 log ρ + c(ρ, z)`
with `c(ρ, z) → c₀`, then `η(ρ, z) → e^{c₀} > 0` and the lapse `N = e^{-σ/2} → 0` as `ρ → 0⁺`. -/
theorem tendsto_horizon_eta_and_lapse {σ c : ℝ × ℝ → ℝ} {z c₀ : ℝ}
    (hσ : ∀ᶠ ρ in 𝓝[>] 0, σ (ρ, z) = -2 * Real.log ρ + c (ρ, z))
    (hc : Tendsto (fun ρ ↦ c (ρ, z)) (𝓝[>] 0) (𝓝 c₀)) :
    Tendsto (fun ρ ↦ wlpEta σ (ρ, z)) (𝓝[>] 0) (𝓝 (Real.exp c₀)) ∧
      Tendsto (fun ρ ↦ Real.exp (-σ (ρ, z) / 2)) (𝓝[>] 0) (𝓝 0) := by
  have hev_eta : (fun ρ ↦ wlpEta σ (ρ, z)) =ᶠ[𝓝[>] 0] fun ρ ↦ Real.exp (c (ρ, z)) := by
    filter_upwards [hσ, self_mem_nhdsWithin] with ρ hρσ hρ0
    rw [mem_Ioi] at hρ0
    rw [wlpEta_apply, hρσ, Real.exp_add]
    have hlog : Real.exp (-2 * Real.log ρ) = (ρ ^ 2)⁻¹ := by
      rw [show -2 * Real.log ρ = -(Real.log (ρ ^ 2)) by rw [Real.log_pow]; ring,
        Real.exp_neg, Real.exp_log (sq_pos_of_pos hρ0)]
    rw [hlog]
    have hρ2 : ρ ^ 2 ≠ 0 := pow_ne_zero 2 hρ0.ne'
    field_simp [hρ2]
  have hev_lapse : (fun ρ ↦ Real.exp (-σ (ρ, z) / 2)) =ᶠ[𝓝[>] 0]
      fun ρ ↦ ρ * Real.exp (-c (ρ, z) / 2) := by
    filter_upwards [hσ, self_mem_nhdsWithin] with ρ hρσ hρ0
    rw [mem_Ioi] at hρ0
    rw [hρσ, show -(-2 * Real.log ρ + c (ρ, z)) / 2 = Real.log ρ + (-c (ρ, z) / 2) by ring,
      Real.exp_add, Real.exp_log hρ0]
  refine ⟨(Real.continuous_exp.tendsto c₀ |>.comp hc).congr' hev_eta.symm, ?_⟩
  have hmul : Tendsto (fun ρ ↦ ρ * Real.exp (-c (ρ, z) / 2)) (𝓝[>] 0)
      (𝓝 (0 * Real.exp (-c₀ / 2))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0) |>.mul
      ((Real.continuous_exp.tendsto _).comp (hc.neg.div_const 2))
  simpa using hmul.congr' hev_lapse.symm

end AxisAndHorizon

/-! ### 4. Section 2 Source Discrepancy Counterexamples -/

section ErrataWitnesses

/-- **Erratum witness for `Definition 1` (`:245`)**: the literal formula
`γ_bad = q + log ρ + (1/2) σ` violates the quadrature relation `Eq. (8)` and makes
`e^{2γ_bad} / η = e^{2q} ≠ e^{2u}` whenever `σ ≠ 0`. Here `σ(ρ, z) = 2ρ`, `ω = 0`, `q(ρ, z) = ρ²/2`
satisfies `Eq. (14)` and `wlpGamma` satisfies `Eq. (8)`, while `γ_bad` fails
`Eq. (8)` at `(1, 0)`. -/
theorem literal_def1_gamma_inconsistent :
    let σ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
    let ω : ℝ × ℝ → ℝ := fun _ ↦ 0
    let q : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 / 2
    let γ_bad : ℝ × ℝ → ℝ := fun p ↦ q p + Real.log p.1 + (1 / 2 : ℝ) * σ p
    IsQQuadratureOn σ ω q meridionalHalfPlane ∧
      IsGammaQuadratureOn σ ω (wlpGamma q σ) meridionalHalfPlane ∧
      ¬ IsGammaQuadratureOn σ ω γ_bad meridionalHalfPlane ∧
      wlpExpTwoU σ γ_bad (1, 0) ≠ Real.exp (2 * wlpU q σ (1, 0)) := by
  dsimp only
  have hσ_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ 2 * p.1) meridionalHalfPlane :=
    contDiffOn_const.mul contDiffOn_fst
  have hq_cd : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) meridionalHalfPlane :=
    (contDiffOn_fst.pow 2).div_const 2
  have hq : IsQQuadratureOn (fun p ↦ 2 * p.1) (fun _ ↦ 0) (fun p ↦ p.1 ^ 2 / 2)
      meridionalHalfPlane := by
    intro p _
    have hρ : partialRho (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) p = p.1 := by
      rw [partialRho_def]
      simp
    have hz : partialZ (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) p = 0 := by
      rw [partialZ_def]; simp
    have hσρ : partialRho (fun p : ℝ × ℝ ↦ 2 * p.1) p = 2 := by
      rw [partialRho_def]; simp
    have hσz : partialZ (fun p : ℝ × ℝ ↦ 2 * p.1) p = 0 := by
      rw [partialZ_def]; simp
    have hωρ : partialRho (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by rw [partialRho_def]; simp
    have hωz : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) p = 0 := by rw [partialZ_def]; simp
    rw [hρ, hz, qOneFormRho_def, qOneFormZ_def, hσρ, hσz, hωρ, hωz]
    constructor <;> ring
  have hγ : IsGammaQuadratureOn (fun p ↦ 2 * p.1) (fun _ ↦ 0)
      (wlpGamma (fun p ↦ p.1 ^ 2 / 2) (fun p ↦ 2 * p.1)) meridionalHalfPlane :=
    (isGammaQuadrature_iff_isQQuadrature isOpen_meridionalHalfPlane Subset.rfl hσ_cd hq_cd).mpr hq
  refine ⟨hq, hγ, ?_, ?_⟩
  · intro hbad
    have h1 := (hbad (1, 0) (by simp)).2
    have hg := (hγ (1, 0) (by simp)).2
    have hρ_bad : partialRho (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2 + Real.log p.1 + (1 / 2 : ℝ) * (2 * p.1))
        (1, 0) = 3 := by
      rw [partialRho_def]
      have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) 1 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
      have hd2 : HasDerivAt Real.log 1 1 :=
        (Real.hasDerivAt_log one_ne_zero).congr_deriv inv_one
      have hd3 : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * (2 * r)) 1 1 := by
        simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_mul (1 / 2 : ℝ)
      have hd := ((hd1.fun_add hd2).fun_add hd3).deriv
      linarith
    have hρ_good : partialRho (wlpGamma (fun p : ℝ × ℝ ↦ p.1 ^ 2 / 2) (fun p ↦ 2 * p.1))
        (1, 0) = 4 := by
      rw [partialRho_def]
      have hfun : (fun r : ℝ ↦ wlpGamma (fun p ↦ p.1 ^ 2 / 2) (fun p ↦ 2 * p.1) (r, 0)) =
          fun r ↦ r ^ 2 / 2 + Real.log r + 2 * r := funext fun r ↦ wlpGamma_def _ _ (r, 0)
      have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) 1 1 := by
        simpa using (hasDerivAt_pow 2 (1 : ℝ)).div_const 2
      have hd2 : HasDerivAt Real.log 1 1 :=
        (Real.hasDerivAt_log one_ne_zero).congr_deriv inv_one
      have hd3 : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 1 := by
        simpa using (hasDerivAt_id' (1 : ℝ)).const_mul 2
      have hd := ((hd1.fun_add hd2).fun_add hd3).deriv
      rw [hfun, hd]
      norm_num
    linarith
  · rw [wlpExpTwoU_def, wlpEta_apply, wlpU_def]
    simp only [Real.log_one, mul_one, one_pow, one_mul, add_zero, ne_eq]
    rw [← Real.exp_sub]
    intro h
    have := Real.exp_injective h
    norm_num at this

/-- **Erratum witness for the horizon condition (`:232`, `:278`)**: literal `ρ ∂_ρ σ → +2`
(realized by `σ(ρ, z) = 2 log ρ`) gives `η = ρ⁴ → 0` and `N = e^{-σ/2} = ρ⁻¹ → +∞` as `ρ → 0⁺`,
contradicting `η > 0` and `N → 0` (`:197`, `:276`); the signed condition `ρ ∂_ρ σ → -2`
(`σ(ρ, z) = -2 log ρ`, matching `:427`) yields `η = 1 > 0` and `N = ρ → 0`. -/
theorem literal_horizon_bc_lapse_blows_up :
    let σ_bad : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.log p.1
    (∀ p ∈ meridionalHalfPlane, p.1 * partialRho σ_bad p = 2) ∧
      Tendsto (fun ρ ↦ wlpEta σ_bad (ρ, 0)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ρ ↦ Real.exp (-σ_bad (ρ, 0) / 2)) (𝓝[>] 0) atTop := by
  dsimp only
  refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
  · have hp0 : p.1 ≠ 0 := hp.ne'
    rw [partialRho_def]
    have hd : HasDerivAt (fun r : ℝ ↦ 2 * Real.log r) (2 * p.1⁻¹) p.1 :=
      (Real.hasDerivAt_log hp0).const_mul 2
    rw [hd.deriv]; field_simp [hp0]
  · have hev : (fun ρ ↦ wlpEta (fun p ↦ 2 * Real.log p.1) (ρ, 0)) =ᶠ[𝓝[>] 0]
        fun ρ ↦ ρ ^ 4 := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      rw [wlpEta_apply, show 2 * Real.log ρ = Real.log (ρ ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (sq_pos_of_pos hρ)]
      ring
    rw [tendsto_congr' hev]
    have h0 : Tendsto (fun ρ : ℝ ↦ ρ ^ 4) (𝓝[>] 0) (𝓝 (0 ^ 4)) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((continuous_pow 4).tendsto 0)
    simpa using h0
  · have hev : (fun ρ ↦ Real.exp (-(2 * Real.log ρ) / 2)) =ᶠ[𝓝[>] 0] fun ρ ↦ ρ⁻¹ := by
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rw [mem_Ioi] at hρ
      rw [show -(2 * Real.log ρ) / 2 = -Real.log ρ by ring, Real.exp_neg, Real.exp_log hρ]
    rw [tendsto_congr' hev]
    exact tendsto_inv_nhdsGT_zero

/-- **Erratum witness for the spatial quotient metric (`:259`)**: the literal formula
`h = η dρ² + η⁻¹ qsf` replaces `dφ²` by `dρ²`, making the `(ρ, z, φ)` metric matrix degenerate
(`det = 0`) whenever `qsf = e^{2γ}(dρ² + dz²)`, whereas `wlpSpatialMetric` (`η dφ² + η⁻¹ qsf`)
has positive determinant `expTwoGamma ^ 2 / η > 0` for `η > 0, expTwoGamma > 0`. -/
theorem literal_spatial_metric_degenerate {η expTwoGamma : ℝ} (hη : 0 < η)
    (hg : 0 < expTwoGamma) :
    let h_lit : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![η + expTwoGamma / η, 0, 0], ![0, expTwoGamma / η, 0], ![0, 0, 0] ]
    h_lit.det = 0 ∧ 0 < (wlpSpatialMetric η expTwoGamma).det := by
  dsimp only
  refine ⟨by simp [Matrix.det_fin_three], ?_⟩
  have hdet : (wlpSpatialMetric η expTwoGamma).det = (expTwoGamma / η) * (expTwoGamma / η) * η := by
    simp [wlpSpatialMetric_def, Matrix.det_fin_three]
  rw [hdet]
  positivity

end ErrataWitnesses

end Papers.arxiv_2602_22501

end

