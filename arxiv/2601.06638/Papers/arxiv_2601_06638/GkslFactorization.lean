module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Lindblad
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2601_06638.LogJumpTransport

/-!
# GKSL / Lindblad Operator Factorization of the Log-Size Jump Generator

This module formalizes Section 5 of Juan J. Segura,
*"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump Transport,
Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`).

## Main declarations

- `Papers.arxiv_2601_06638.diagonalDensity`: diagonal density `p(\xi) = \rho(\xi, \xi)`
  (`\eqref{eq:diag}`).
- `Papers.arxiv_2601_06638.gkslJumpKernel`, `Papers.arxiv_2601_06638.gkslJumpOp`,
  `Papers.arxiv_2601_06638.gkslJumpAdjointOp`, and
  `Papers.arxiv_2601_06638.integral_gkslJumpOp_mul_eq`: nonlocal jump kernel
  `L(\xi, \eta) = \mathbf{1}_{\xi \le \eta} \sqrt{\lambda(\eta)} \sqrt{K(\eta - \xi)}`
  (`\eqref{eq:Ldef}`), nonlocal jump operator `L`, formal `L^2(\mathbb{R})` adjoint `L^\dagger`,
  and Fubini inner-product adjointness.
- `Papers.arxiv_2601_06638.gkslKernelSandwich`,
  `Papers.arxiv_2601_06638.gkslKernelAdjointMul`, `Papers.arxiv_2601_06638.gkslCommutator`,
  `Papers.arxiv_2601_06638.gkslDiagonalCommutator`, and
  `Papers.arxiv_2601_06638.gkslFullGenerator`: full two-variable integral-kernel actions
  `(L \rho L^\dagger)(\xi, \xi')`, `(L^\dagger L)(\xi, \xi')`, `-i[H_0, \rho](\xi, \xi')`, and
  the full GKSL generator (`\eqref{eq:GKSL}`).
- `Papers.arxiv_2601_06638.gkslDiagonalGain`, `Papers.arxiv_2601_06638.gkslAdjointMulDiag`,
  `Papers.arxiv_2601_06638.gkslDiagonalDissipator`,
 - `Papers.arxiv_2601_06638.gkslKernelSandwich_rankOne_eq`,
  `Papers.arxiv_2601_06638.diagonalDensity_gkslKernelSandwich_rankOne`,
  `Papers.arxiv_2601_06638.diagonalDensity_gkslDiagonalSandwich_eq`,
  `Papers.arxiv_2601_06638.integral_gkslFullGenerator_diag_eq_zero`,
  `Papers.arxiv_2601_06638.gkslCommutator_diag_eq_zero`,
  `Papers.arxiv_2601_06638.integral_gkslCommutator_diag_eq_zero`,
  `Papers.arxiv_2601_06638.gkslDiagonalGain_eq_gain_integral`,
  `Papers.arxiv_2601_06638.gkslAdjointMulDiag_eq_jumpRate`,
  `Papers.arxiv_2601_06638.gkslDiagonalDissipator_eq_logMasterRhs`, and
  `Papers.arxiv_2601_06638.deriv_eq_gkslDiagonalDissipator_iff_logMasterRhs`: proof of the
  Diagonal reproduction claim (Section 5.1, lines 247–252), rank-1 / diagonal sandwich
  factorizations, vanishing of the Hamiltonian commutator on the diagonal, and trace
  preservation of `gkslFullGenerator`.
- `Papers.arxiv_2601_06638.sqAmplitudeRate` and `Papers.arxiv_2601_06638.sqAmplitudeKernel`:
  constrained squared-amplitude parameterization for inverse modeling preserving nonnegativity
  and unit normalization (Section 5.1, lines 254–255).
- `Papers.arxiv_2601_06638.discreteGkslJumpMatrix`,
  `Papers.arxiv_2601_06638.lindbladOp_diagonal_reproduces_master`,
  `Papers.arxiv_2601_06638.trace_lindbladOp_discreteGksl_eq_zero`,
  `Papers.arxiv_2601_06638.isHermitian_lindbladOp_discreteGksl`,
  `Papers.arxiv_2601_06638.existsUnique_hasDerivAt_discreteGksl`, and
  `Papers.arxiv_2601_06638.isDensityMatrix_of_hasDerivAt_discreteGksl`: finite-grid bridge to
  `QuantumInformation.lindbladOp` proving exact diagonal master-equation reproduction for
  arbitrary Hermitian `H_0`, trace preservation, Hermiticity preservation, global ODE
  existence/uniqueness, and forward-time preservation of `QuantumInformation.IsDensityMatrix`.
- `Papers.arxiv_2601_06638.gksl_diagonal_reproduction_witness` and
  `Papers.arxiv_2601_06638.discreteGksl_densityFlow_witness`: concrete non-vacuity witnesses
  for the continuous exponential jump kernel, a `Fin 2` `QuantumInformation.lindbladOp` system
  with nonzero Hermitian `H_0`, and its unique forward-time density-matrix trajectory.

## Source correspondence

- Section 5 (, compiled `.tex` lines 215–256, `\eqref{eq:diag}`–`\eqref{eq:GKSL}`
  and Claim (Diagonal reproduction)).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set
open scoped Matrix

/-! ### Section 5.1: Nonlocal Jump Operator and Formal `L^2(\mathbb{R})` Adjoint -/

/-- Diagonal density `p(\xi) = \rho(\xi, \xi)` extracted from a position-representation operator
kernel `\rho(\xi, \eta)` (`\eqref{eq:diag}`). -/
def diagonalDensity (ρ : ℝ → ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ρ ξ ξ

theorem diagonalDensity_def (ρ : ℝ → ℝ → ℝ) :
    diagonalDensity ρ = fun ξ ↦ ρ ξ ξ := by rfl

@[simp, grind =]
theorem diagonalDensity_apply (ρ : ℝ → ℝ → ℝ) (ξ : ℝ) :
    diagonalDensity ρ ξ = ρ ξ ξ := by rfl

/-- Integral kernel
`L(\xi, \eta) = \mathbf{1}_{\xi \le \eta} \sqrt{\lambda(\eta)} \sqrt{K(\eta - \xi)}`
of the nonlocal jump operator `L` (`\eqref{eq:Ldef}`). -/
noncomputable def gkslJumpKernel (lam K : ℝ → ℝ) (ξ η : ℝ) : ℝ :=
  if ξ ≤ η then Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) else 0

theorem gkslJumpKernel_def (lam K : ℝ → ℝ) :
    gkslJumpKernel lam K =
      fun ξ η ↦ if ξ ≤ η then Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) else 0 := by rfl

@[simp, grind =]
theorem gkslJumpKernel_apply (lam K : ℝ → ℝ) (ξ η : ℝ) :
    gkslJumpKernel lam K ξ η =
      if ξ ≤ η then Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) else 0 := by rfl

/-- Evaluation of `gkslJumpKernel` on the upper triangle `\xi \le \eta`. -/
theorem gkslJumpKernel_of_le (lam K : ℝ → ℝ) {ξ η : ℝ} (h : ξ ≤ η) :
    gkslJumpKernel lam K ξ η = Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) :=
  ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)

/-- Vanishing of `gkslJumpKernel` below the diagonal `\eta < \xi`. -/
theorem gkslJumpKernel_of_gt (lam K : ℝ → ℝ) {ξ η : ℝ} (h : η < ξ) :
    gkslJumpKernel lam K ξ η = 0 :=
  ite_eq_right_iff.mpr fun hle ↦ False.elim (not_le.mpr h hle)

/-- Nonlocal jump operator
`(L\psi)(\xi) = \int_\xi^\infty \sqrt{\lambda(\eta)} \sqrt{K(\eta - \xi)} \psi(\eta) \mathrm{d}\eta`
(`\eqref{eq:Ldef}`). -/
noncomputable def gkslJumpOp (lam K ψ : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ η in Ioi ξ, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * ψ η

theorem gkslJumpOp_def (lam K ψ : ℝ → ℝ) :
    gkslJumpOp lam K ψ =
      fun ξ ↦ ∫ η in Ioi ξ, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * ψ η := by rfl

@[simp, grind =]
theorem gkslJumpOp_apply (lam K ψ : ℝ → ℝ) (ξ : ℝ) :
    gkslJumpOp lam K ψ ξ =
      ∫ η in Ioi ξ, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * ψ η := by rfl

/-- Formal `L^2(\mathbb{R})` adjoint jump operator
`(L^\dagger \varphi)(\eta) = \int_{-\infty}^\eta \sqrt{\lambda(\eta)} \sqrt{K(\eta - \xi)}`
`\varphi(\xi) \mathrm{d}\xi` associated with `gkslJumpOp`. -/
noncomputable def gkslJumpAdjointOp (lam K φ : ℝ → ℝ) (η : ℝ) : ℝ :=
  ∫ ξ in Iio η, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * φ ξ

theorem gkslJumpAdjointOp_def (lam K φ : ℝ → ℝ) :
    gkslJumpAdjointOp lam K φ =
      fun η ↦ ∫ ξ in Iio η, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * φ ξ := by rfl

@[simp, grind =]
theorem gkslJumpAdjointOp_apply (lam K φ : ℝ → ℝ) (η : ℝ) :
    gkslJumpAdjointOp lam K φ η =
      ∫ ξ in Iio η, Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * φ ξ := by rfl

/-- Formal `L^2(\mathbb{R})` adjoint inner-product identity
`\int_{\mathbb{R}} (L\psi)(\xi) \varphi(\xi) \mathrm{d}\xi =`
`\int_{\mathbb{R}} \psi(\eta) (L^\dagger \varphi)(\eta) \mathrm{d}\eta`
proved via Fubini's theorem (`MeasureTheory.integral_integral_swap`). -/
theorem integral_gkslJumpOp_mul_eq (lam K ψ φ : ℝ → ℝ)
    (hint : Integrable
      (fun p : ℝ × ℝ ↦
        if p.1 < p.2 then Real.sqrt (lam p.2) * Real.sqrt (K (p.2 - p.1)) * ψ p.2 * φ p.1
        else 0)
      (volume.prod volume)) :
    (∫ ξ : ℝ, gkslJumpOp lam K ψ ξ * φ ξ) =
      ∫ η : ℝ, ψ η * gkslJumpAdjointOp lam K φ η := by
  have hlhs :
      (∫ ξ : ℝ, gkslJumpOp lam K ψ ξ * φ ξ) =
        ∫ ξ : ℝ, ∫ η : ℝ,
          if ξ < η then Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * ψ η * φ ξ else 0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [gkslJumpOp_apply, ← integral_mul_const, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    by_cases h : ξ < η
    · have hmem : η ∈ Ioi ξ := h
      rw [indicator_of_mem hmem, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]
    · have hmem : η ∉ Ioi ξ := h
      rw [indicator_of_notMem hmem, ite_eq_right_iff.mpr fun hlt ↦ False.elim (h hlt)]
  have hrhs :
      (∫ η : ℝ, ψ η * gkslJumpAdjointOp lam K φ η) =
        ∫ η : ℝ, ∫ ξ : ℝ,
          if ξ < η then Real.sqrt (lam η) * Real.sqrt (K (η - ξ)) * ψ η * φ ξ else 0 := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    rw [gkslJumpAdjointOp_apply, ← integral_const_mul, ← integral_indicator measurableSet_Iio]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    by_cases h : ξ < η
    · have hmem : ξ ∈ Iio η := h
      rw [indicator_of_mem hmem, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot h)]
      ring
    · have hmem : ξ ∉ Iio η := h
      rw [indicator_of_notMem hmem, ite_eq_right_iff.mpr fun hlt ↦ False.elim (h hlt)]
  rw [hlhs, hrhs, integral_integral_swap hint]

/-! ### Section 5.1: Integral-Kernel GKSL Generator and Diagonal Reproduction -/

/-- Full integral-kernel jump-sandwich action
`(L \rho L^\dagger)(\xi, \xi') =`
`\iint_{\mathbb{R}^2} L(\xi, \eta) \rho(\eta, \eta') L(\xi',
  \eta') \mathrm{d}\eta' \mathrm{d}\eta`. -/
noncomputable def gkslKernelSandwich (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (ξ ξ' : ℝ) : ℝ :=
  ∫ η : ℝ, ∫ η' : ℝ, gkslJumpKernel lam K ξ η * ρ η η' * gkslJumpKernel lam K ξ' η'

theorem gkslKernelSandwich_def (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) :
    gkslKernelSandwich lam K ρ = fun ξ ξ' ↦
      ∫ η : ℝ, ∫ η' : ℝ, gkslJumpKernel lam K ξ η * ρ η η' * gkslJumpKernel lam K ξ' η' := by
  rfl

@[simp, grind =]
theorem gkslKernelSandwich_apply (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (ξ ξ' : ℝ) :
    gkslKernelSandwich lam K ρ ξ ξ' =
      ∫ η : ℝ, ∫ η' : ℝ, gkslJumpKernel lam K ξ η * ρ η η' * gkslJumpKernel lam K ξ' η' := by
  rfl

/-- Full integral-kernel product
`(L^\dagger L)(\xi, \xi') = \int_{-\infty}^\infty L(\zeta, \xi) L(\zeta, \xi') \mathrm{d}\zeta`. -/
noncomputable def gkslKernelAdjointMul (lam K : ℝ → ℝ) (ξ ξ' : ℝ) : ℝ :=
  ∫ ζ : ℝ, gkslJumpKernel lam K ζ ξ * gkslJumpKernel lam K ζ ξ'

theorem gkslKernelAdjointMul_def (lam K : ℝ → ℝ) :
    gkslKernelAdjointMul lam K =
      fun ξ ξ' ↦ ∫ ζ : ℝ, gkslJumpKernel lam K ζ ξ * gkslJumpKernel lam K ζ ξ' := by rfl

@[simp, grind =]
theorem gkslKernelAdjointMul_apply (lam K : ℝ → ℝ) (ξ ξ' : ℝ) :
    gkslKernelAdjointMul lam K ξ ξ' =
      ∫ ζ : ℝ, gkslJumpKernel lam K ζ ξ * gkslJumpKernel lam K ζ ξ' := by rfl

/-- Integral-kernel Hamiltonian commutator
`(-i[H_0, \rho])(\xi, \xi') =`
`-i \int_{-\infty}^\infty (H_0(\xi, \eta)\rho(\eta, \xi') - \rho(\xi, \eta)H_0(\eta, \xi'))`
`\mathrm{d}\eta` (`\eqref{eq:GKSL}`). -/
noncomputable def gkslCommutator (H₀ ρ : ℝ → ℝ → ℂ) (ξ ξ' : ℝ) : ℂ :=
  -Complex.I * ∫ η : ℝ, (H₀ ξ η * ρ η ξ' - ρ ξ η * H₀ η ξ')

theorem gkslCommutator_def (H₀ ρ : ℝ → ℝ → ℂ) :
    gkslCommutator H₀ ρ =
      fun ξ ξ' ↦ -Complex.I * ∫ η : ℝ, (H₀ ξ η * ρ η ξ' - ρ ξ η * H₀ η ξ') := by rfl

@[simp, grind =]
theorem gkslCommutator_apply (H₀ ρ : ℝ → ℝ → ℂ) (ξ ξ' : ℝ) :
    gkslCommutator H₀ ρ ξ ξ' =
      -Complex.I * ∫ η : ℝ, (H₀ ξ η * ρ η ξ' - ρ ξ η * H₀ η ξ') := by rfl

/-- Diagonal evaluation of the Hamiltonian commutator `-i[H_0, \rho]` on a diagonal operator
`\rho(\eta, \eta') = p(\eta)\delta(\eta - \eta')`:
`-i (H_0(\xi, \xi) p(\xi) - p(\xi) H_0(\xi, \xi))`. -/
noncomputable def gkslDiagonalCommutator (H₀ : ℝ → ℝ → ℂ) (p : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  -Complex.I * (H₀ ξ ξ * p ξ - p ξ * H₀ ξ ξ)

theorem gkslDiagonalCommutator_def (H₀ : ℝ → ℝ → ℂ) (p : ℝ → ℂ) :
    gkslDiagonalCommutator H₀ p = fun ξ ↦ -Complex.I * (H₀ ξ ξ * p ξ - p ξ * H₀ ξ ξ) := by rfl

@[simp, grind =]
theorem gkslDiagonalCommutator_apply (H₀ : ℝ → ℝ → ℂ) (p : ℝ → ℂ) (ξ : ℝ) :
    gkslDiagonalCommutator H₀ p ξ = -Complex.I * (H₀ ξ ξ * p ξ - p ξ * H₀ ξ ξ) := by rfl

/-- Full GKSL master-equation generator
`(-i[H_0, \rho] + L\rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\})(\xi, \xi')`
in position representation (`\eqref{eq:GKSL}`). -/
noncomputable def gkslFullGenerator
    (H₀ : ℝ → ℝ → ℂ) (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℂ) (ξ ξ' : ℝ) : ℂ :=
  gkslCommutator H₀ ρ ξ ξ' +
    (∫ η : ℝ, ∫ η' : ℝ,
      (gkslJumpKernel lam K ξ η : ℂ) * ρ η η' * (gkslJumpKernel lam K ξ' η' : ℂ)) -
    (1 / 2 : ℂ) *
      ((∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ') +
       (∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ' : ℂ)))

theorem gkslFullGenerator_def (H₀ : ℝ → ℝ → ℂ) (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℂ) :
    gkslFullGenerator H₀ lam K ρ = fun ξ ξ' ↦
      gkslCommutator H₀ ρ ξ ξ' +
        (∫ η : ℝ, ∫ η' : ℝ,
          (gkslJumpKernel lam K ξ η : ℂ) * ρ η η' * (gkslJumpKernel lam K ξ' η' : ℂ)) -
        (1 / 2 : ℂ) *
          ((∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ') +
           (∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ' : ℂ))) := by rfl

@[simp, grind =]
theorem gkslFullGenerator_apply
    (H₀ : ℝ → ℝ → ℂ) (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℂ) (ξ ξ' : ℝ) :
    gkslFullGenerator H₀ lam K ρ ξ ξ' =
      gkslCommutator H₀ ρ ξ ξ' +
        (∫ η : ℝ, ∫ η' : ℝ,
          (gkslJumpKernel lam K ξ η : ℂ) * ρ η η' * (gkslJumpKernel lam K ξ' η' : ℂ)) -
        (1 / 2 : ℂ) *
          ((∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ') +
           (∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ' : ℂ))) := by rfl

/-- Diagonal gain matrix element `\langle\xi|L \rho L^\dagger|\xi\rangle` for a diagonal density
`\rho(\eta, \eta') = p(\eta)\delta(\eta - \eta')`:
`\int_\xi^\infty (\sqrt{\lambda(\eta)}\sqrt{K(\eta - \xi)})^2 p(\eta) \mathrm{d}\eta`. -/
noncomputable def gkslDiagonalGain (lam K p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ η in Ioi ξ, (Real.sqrt (lam η) * Real.sqrt (K (η - ξ))) ^ 2 * p η

theorem gkslDiagonalGain_def (lam K p : ℝ → ℝ) :
    gkslDiagonalGain lam K p =
      fun ξ ↦ ∫ η in Ioi ξ, (Real.sqrt (lam η) * Real.sqrt (K (η - ξ))) ^ 2 * p η := by rfl

@[simp, grind =]
theorem gkslDiagonalGain_apply (lam K p : ℝ → ℝ) (ξ : ℝ) :
    gkslDiagonalGain lam K p ξ =
      ∫ η in Ioi ξ, (Real.sqrt (lam η) * Real.sqrt (K (η - ξ))) ^ 2 * p η := by rfl

/-- Diagonal element `(L^\dagger L)(\xi, \xi)` of the positive operator `L^\dagger L`:
`\int_{-\infty}^\xi (\sqrt{\lambda(\xi)}\sqrt{K(\xi - \zeta)})^2 \mathrm{d}\zeta`. -/
noncomputable def gkslAdjointMulDiag (lam K : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ∫ ζ in Iio ξ, (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - ζ))) ^ 2

theorem gkslAdjointMulDiag_def (lam K : ℝ → ℝ) :
    gkslAdjointMulDiag lam K =
      fun ξ ↦ ∫ ζ in Iio ξ, (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - ζ))) ^ 2 := by rfl

@[simp, grind =]
theorem gkslAdjointMulDiag_apply (lam K : ℝ → ℝ) (ξ : ℝ) :
    gkslAdjointMulDiag lam K ξ =
      ∫ ζ in Iio ξ, (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - ζ))) ^ 2 := by rfl

/-- Diagonal evaluation `\langle\xi|\mathcal{D}[\rho]|\xi\rangle` of the GKSL dissipator
`\mathcal{D}[\rho] = L \rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\}` (`\eqref{eq:GKSL}`) on a
diagonal state with density `p`. -/
noncomputable def gkslDiagonalDissipator (lam K p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  gkslDiagonalGain lam K p ξ -
    (1 / 2 : ℝ) * (gkslAdjointMulDiag lam K ξ * p ξ + p ξ * gkslAdjointMulDiag lam K ξ)

theorem gkslDiagonalDissipator_def (lam K p : ℝ → ℝ) :
    gkslDiagonalDissipator lam K p = fun ξ ↦ gkslDiagonalGain lam K p ξ -
      (1 / 2 : ℝ) * (gkslAdjointMulDiag lam K ξ * p ξ + p ξ * gkslAdjointMulDiag lam K ξ) := by
  rfl

@[simp, grind =]
theorem gkslDiagonalDissipator_apply (lam K p : ℝ → ℝ) (ξ : ℝ) :
    gkslDiagonalDissipator lam K p ξ = gkslDiagonalGain lam K p ξ -
      (1 / 2 : ℝ) * (gkslAdjointMulDiag lam K ξ * p ξ + p ξ * gkslAdjointMulDiag lam K ξ) := by
  rfl

/-- Representation of `gkslDiagonalGain` directly in terms of `gkslJumpKernel`. -/
theorem gkslDiagonalGain_eq_integral_gkslJumpKernel_sq (lam K p : ℝ → ℝ) (ξ : ℝ) :
    gkslDiagonalGain lam K p ξ = ∫ η in Ioi ξ, gkslJumpKernel lam K ξ η ^ 2 * p η := by
  rw [gkslDiagonalGain_apply]
  refine setIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
  rw [gkslJumpKernel_of_le lam K (le_of_lt hη)]

/-- Diagonal density of the diagonal multiplication-operator sandwich
`\rho_{\mathrm{diag}}(\xi, \xi') =
\int_{\mathbb{R}} L(\xi, \eta) p(\eta) L(\xi', \eta) \mathrm{d}\eta`
matches `gkslDiagonalGain lam K p \xi`. -/
theorem diagonalDensity_gkslDiagonalSandwich_eq (lam K p : ℝ → ℝ) (ξ : ℝ) :
    diagonalDensity
      (fun x x' ↦ ∫ η : ℝ, gkslJumpKernel lam K x η * p η * gkslJumpKernel lam K x' η) ξ =
      gkslDiagonalGain lam K p ξ := by
  rw [diagonalDensity_apply, gkslDiagonalGain_eq_integral_gkslJumpKernel_sq,
    setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  by_cases h : ξ ≤ η
  · rw [indicator_of_mem (mem_Ici.mpr h), gkslJumpKernel_of_le lam K h]
    ring
  · rw [indicator_of_notMem (mem_Ici.not.mpr h), gkslJumpKernel_of_gt lam K (not_le.mp h),
      zero_mul, zero_mul]

private lemma gkslJumpOp_eq_integral_gkslJumpKernel (lam K ψ : ℝ → ℝ) (ξ : ℝ) :
    gkslJumpOp lam K ψ ξ = ∫ η : ℝ, gkslJumpKernel lam K ξ η * ψ η := by
  rw [gkslJumpOp_apply, setIntegral_congr_set Ioi_ae_eq_Ici, ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
  dsimp only
  by_cases h : ξ ≤ η
  · rw [indicator_of_mem (mem_Ici.mpr h), gkslJumpKernel_of_le lam K h]
  · rw [indicator_of_notMem (mem_Ici.not.mpr h), gkslJumpKernel_of_gt lam K (not_le.mp h),
      zero_mul]

/-- Rank-1 operator factorization of `gkslKernelSandwich`: for a rank-1 kernel
`\rho(\eta, \eta') = \psi(\eta)\varphi(\eta')`,
`(L(\psi \otimes \varphi)L^\dagger)(\xi, \xi') = (L\psi)(\xi)(L\varphi)(\xi')`. -/
theorem gkslKernelSandwich_rankOne_eq (lam K ψ φ : ℝ → ℝ) (ξ ξ' : ℝ) :
    gkslKernelSandwich lam K (fun η η' ↦ ψ η * φ η') ξ ξ' =
      gkslJumpOp lam K ψ ξ * gkslJumpOp lam K φ ξ' := by
  rw [gkslKernelSandwich_apply, gkslJumpOp_eq_integral_gkslJumpKernel,
    gkslJumpOp_eq_integral_gkslJumpKernel]
  have hinner :
      (fun η : ℝ ↦
        ∫ η' : ℝ, gkslJumpKernel lam K ξ η * (ψ η * φ η') * gkslJumpKernel lam K ξ' η') =
      fun η : ℝ ↦ (gkslJumpKernel lam K ξ η * ψ η) *
        ∫ η' : ℝ, gkslJumpKernel lam K ξ' η' * φ η' := by
    ext η
    have hcongr :
        (fun η' : ℝ ↦ gkslJumpKernel lam K ξ η * (ψ η * φ η') * gkslJumpKernel lam K ξ' η') =
        fun η' : ℝ ↦ (gkslJumpKernel lam K ξ η * ψ η) * (gkslJumpKernel lam K ξ' η' * φ η') := by
      ext η'
      ring
    rw [hcongr, integral_const_mul]
  rw [hinner, integral_mul_const]

/-- Diagonal density of a pure rank-1 state `|\psi\rangle\langle\psi|` under the jump sandwich
`L(|\psi\rangle\langle\psi|)L^\dagger` equals `((L\psi)(\xi))^2`. -/
theorem diagonalDensity_gkslKernelSandwich_rankOne (lam K ψ : ℝ → ℝ) (ξ : ℝ) :
    diagonalDensity (gkslKernelSandwich lam K (fun η η' ↦ ψ η * ψ η')) ξ =
      (gkslJumpOp lam K ψ ξ) ^ 2 := by
  rw [diagonalDensity_apply, gkslKernelSandwich_rankOne_eq, sq]

/-- Diagonal evaluation `(L^\dagger L)(\xi, \xi)` of `gkslKernelAdjointMul` coincides with
`gkslAdjointMulDiag`. -/
theorem gkslKernelAdjointMul_diag_eq_gkslAdjointMulDiag (lam K : ℝ → ℝ) (ξ : ℝ) :
    gkslKernelAdjointMul lam K ξ ξ = gkslAdjointMulDiag lam K ξ := by
  rw [gkslKernelAdjointMul_apply, gkslAdjointMulDiag_apply]
  have h1 :
      (∫ ζ : ℝ, gkslJumpKernel lam K ζ ξ * gkslJumpKernel lam K ζ ξ) =
        ∫ ζ in Iic ξ, (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - ζ))) ^ 2 := by
    rw [← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
    dsimp only
    by_cases h : ζ ≤ ξ
    · have hmem : ζ ∈ Iic ξ := h
      rw [indicator_of_mem hmem, gkslJumpKernel_of_le lam K h, sq]
    · have hmem : ζ ∉ Iic ξ := h
      rw [indicator_of_notMem hmem, gkslJumpKernel_of_gt lam K (not_le.mp h), mul_zero]
  rw [h1]
  exact setIntegral_congr_set Iio_ae_eq_Iic.symm

/-- On any diagonal operator `\rho(\eta, \eta') = p(\eta)\delta(\eta - \eta')` and for arbitrary
`H_0` (not only `H_0 = 0`), the diagonal of `-i[H_0, \rho]` vanishes identically. -/
theorem gkslCommutator_diag_eq_zero (H₀ : ℝ → ℝ → ℂ) (p : ℝ → ℂ) (ξ : ℝ) :
    gkslDiagonalCommutator H₀ p ξ = 0 := by
  rw [gkslDiagonalCommutator_apply]
  ring

/-- For general integral kernels `\rho(\xi, \eta)` and `H_0(\xi, \eta)`, the integrated diagonal
of `-i[H_0, \rho]` vanishes by Fubini's theorem (`\mathrm{Tr}(-i[H_0, \rho]) = 0`). -/
theorem integral_gkslCommutator_diag_eq_zero (H₀ ρ : ℝ → ℝ → ℂ)
    (h1 : Integrable (fun p : ℝ × ℝ ↦ H₀ p.1 p.2 * ρ p.2 p.1) (volume.prod volume))
    (h2 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * H₀ p.2 p.1) (volume.prod volume)) :
    (∫ ξ : ℝ, gkslCommutator H₀ ρ ξ ξ) = 0 := by
  have hpoint :
      (∫ ξ : ℝ, gkslCommutator H₀ ρ ξ ξ) =
        -Complex.I * ∫ ξ : ℝ, ∫ η : ℝ, (H₀ ξ η * ρ η ξ - ρ ξ η * H₀ η ξ) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [gkslCommutator_apply]
  have hsub :
      (∫ ξ : ℝ, ∫ η : ℝ, (H₀ ξ η * ρ η ξ - ρ ξ η * H₀ η ξ)) =
        (∫ ξ : ℝ, ∫ η : ℝ, H₀ ξ η * ρ η ξ) - (∫ ξ : ℝ, ∫ η : ℝ, ρ ξ η * H₀ η ξ) := by
    have hae :
        ∀ᵐ ξ : ℝ,
          (∫ η : ℝ, (H₀ ξ η * ρ η ξ - ρ ξ η * H₀ η ξ)) =
            (∫ η : ℝ, H₀ ξ η * ρ η ξ) - (∫ η : ℝ, ρ ξ η * H₀ η ξ) := by
      filter_upwards [h1.prod_right_ae, h2.prod_right_ae] with ξ h1ξ h2ξ
      exact integral_sub h1ξ h2ξ
    rw [integral_congr_ae hae, integral_sub h1.integral_prod_left h2.integral_prod_left]
  rw [hpoint, hsub, integral_integral_swap h1]
  have hswap :
      (∫ η : ℝ, ∫ ξ : ℝ, H₀ ξ η * ρ η ξ) = ∫ ξ : ℝ, ∫ η : ℝ, ρ ξ η * H₀ η ξ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    ring
  rw [hswap, sub_self, mul_zero]

/-- When `H_0 = 0`, the commutator term in `gkslFullGenerator` vanishes identically. -/
theorem gkslFullGenerator_zero_hamiltonian (lam K : ℝ → ℝ) (ρ : ℝ → ℝ → ℂ) (ξ ξ' : ℝ) :
    gkslFullGenerator 0 lam K ρ ξ ξ' =
      (∫ η : ℝ, ∫ η' : ℝ,
        (gkslJumpKernel lam K ξ η : ℂ) * ρ η η' * (gkslJumpKernel lam K ξ' η' : ℂ)) -
      (1 / 2 : ℂ) *
        ((∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ') +
         (∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ' : ℂ))) := by
  rw [gkslFullGenerator_apply, gkslCommutator_apply]
  simp only [Pi.zero_apply, zero_mul, mul_zero, sub_self, integral_zero, zero_add]

private lemma image_add_Ioi_zero (ξ : ℝ) :
    (fun u : ℝ ↦ ξ + u) '' Ioi 0 = Ioi ξ := by
  ext η
  simp only [mem_image, mem_Ioi]
  constructor
  · rintro ⟨u, hu, rfl⟩
    linarith
  · intro hη
    exact ⟨η - ξ, sub_pos.mpr hη, add_sub_cancel ξ η⟩

/-- First identity in the Diagonal reproduction proof sketch (lines 250–251):
`\langle\xi|L \rho L^\dagger|\xi\rangle` equals
`\int_0^\infty \lambda(\xi + u) K(u) p(\xi + u) \mathrm{d}u`
for nonnegative jump rate `\lambda` and nonnegative jump kernel `K`. -/
theorem gkslDiagonalGain_eq_gain_integral (lam K p : ℝ → ℝ) (ξ : ℝ)
    (hlam : ∀ η > ξ, 0 ≤ lam η) (hK : ∀ u > 0, 0 ≤ K u) :
    gkslDiagonalGain lam K p ξ = ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u) := by
  simp only [gkslDiagonalGain_apply]
  have hmono : MonotoneOn (fun u : ℝ ↦ ξ + u) (Ioi 0) := by
    intro a _ b _ hab
    linarith
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ ξ + t) 1 (Ioi 0) u := by
    intro u _
    exact ((hasDerivAt_id u).const_add ξ).hasDerivWithinAt
  have himg :=
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono
      (fun η ↦ (Real.sqrt (lam η) * Real.sqrt (K (η - ξ))) ^ 2 * p η)
  rw [image_add_Ioi_zero ξ] at himg
  rw [himg]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hη : ξ < ξ + u := lt_add_of_pos_right ξ hu
  simp only [one_smul, add_sub_cancel_left, mul_pow,
    Real.sq_sqrt (hlam (ξ + u) hη), Real.sq_sqrt (hK u hu)]

/-- Continuous integral-kernel trace preservation
`\mathrm{Tr}(-i[H_0, \rho] + \mathcal{D}[\rho]) = 0`
for `gkslFullGenerator`: under product integrability on `ℝ^3` and `ℝ^2`, the integral of the
diagonal `(gkslFullGenerator H₀ lam K ρ) \xi \xi` vanishes identically for arbitrary `H_0` and
`K`. -/
theorem integral_gkslFullGenerator_diag_eq_zero (H₀ : ℝ → ℝ → ℂ) (lam K : ℝ → ℝ)
    (ρ : ℝ → ℝ → ℂ)
    (hcomm1 : Integrable (fun p : ℝ × ℝ ↦ H₀ p.1 p.2 * ρ p.2 p.1) (volume.prod volume))
    (hcomm2 : Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * H₀ p.2 p.1) (volume.prod volume))
    (hdiss : Integrable
      (fun q : ℝ × (ℝ × ℝ) ↦
        (gkslJumpKernel lam K q.1 q.2.1 : ℂ) * ρ q.2.1 q.2.2 *
          (gkslJumpKernel lam K q.1 q.2.2 : ℂ))
      (volume.prod (volume.prod volume)))
    (hanticomm : Integrable
      (fun p : ℝ × ℝ ↦ (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1)
      (volume.prod volume)) :
    (∫ ξ : ℝ, gkslFullGenerator H₀ lam K ρ ξ ξ) = 0 := by
  let sandwichDiag : ℝ → ℂ := fun ξ ↦
    ∫ η : ℝ, ∫ η' : ℝ,
      (gkslJumpKernel lam K ξ η : ℂ) * ρ η η' * (gkslJumpKernel lam K ξ η' : ℂ)
  let antiDiag : ℝ → ℂ := fun ξ ↦
    (1 / 2 : ℂ) *
      ((∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ) +
       (∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ : ℂ)))
  have hcomm_int : Integrable (fun ξ : ℝ ↦ gkslCommutator H₀ ρ ξ ξ) := by
    have hsub : Integrable (fun ξ : ℝ ↦ ∫ η : ℝ, (H₀ ξ η * ρ η ξ - ρ ξ η * H₀ η ξ)) := by
      have hdiff : Integrable (fun p : ℝ × ℝ ↦ H₀ p.1 p.2 * ρ p.2 p.1 - ρ p.1 p.2 * H₀ p.2 p.1)
          (volume.prod volume) := hcomm1.sub hcomm2
      exact hdiff.integral_prod_left
    simpa only [gkslCommutator_apply] using hsub.const_mul (-Complex.I)
  have hsand_int : Integrable sandwichDiag := by
    have h1 := hdiss.integral_prod_left
    refine h1.congr ?_
    filter_upwards [hdiss.prod_right_ae] with ξ hξ
    exact integral_prod _ hξ
  have hanti1_int : Integrable (fun ξ : ℝ ↦ ∫ η : ℝ,
    (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ) :=
    hanticomm.integral_prod_left
  have hanticomm_swap :
      Integrable (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * (gkslKernelAdjointMul lam K p.2 p.1 : ℂ))
        (volume.prod volume) := by
    have hswap := hanticomm.swap
    refine hswap.congr (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
    ring
  have hanti2_int : Integrable (fun ξ : ℝ ↦ ∫ η : ℝ,
    ρ ξ η * (gkslKernelAdjointMul lam K η ξ : ℂ)) :=
    hanticomm_swap.integral_prod_left
  have hanti_int : Integrable antiDiag := (hanti1_int.add hanti2_int).const_mul (1 / 2 : ℂ)
  have hgen_eq :
      (fun ξ : ℝ ↦ gkslFullGenerator H₀ lam K ρ ξ ξ) =
        fun ξ ↦ (gkslCommutator H₀ ρ ξ ξ + sandwichDiag ξ) - antiDiag ξ := by
    ext ξ
    simp only [gkslFullGenerator_apply, sandwichDiag, antiDiag]
  have hint_sub :
      (∫ ξ : ℝ, (gkslCommutator H₀ ρ ξ ξ + sandwichDiag ξ) - antiDiag ξ) =
        (∫ ξ : ℝ, gkslCommutator H₀ ρ ξ ξ + sandwichDiag ξ) - ∫ ξ : ℝ, antiDiag ξ :=
    integral_sub (hcomm_int.add hsand_int) hanti_int
  have hint_add :
      (∫ ξ : ℝ, gkslCommutator H₀ ρ ξ ξ + sandwichDiag ξ) =
        (∫ ξ : ℝ, gkslCommutator H₀ ρ ξ ξ) + ∫ ξ : ℝ, sandwichDiag ξ :=
    integral_add hcomm_int hsand_int
  rw [hgen_eq, hint_sub, hint_add, integral_gkslCommutator_diag_eq_zero H₀ ρ hcomm1 hcomm2,
    zero_add]
  have hsand_eq : (∫ ξ : ℝ, sandwichDiag ξ) =
      ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1 := by
    have h1 : (∫ ξ : ℝ, sandwichDiag ξ) =
        ∫ ξ : ℝ, ∫ p : ℝ × ℝ,
          (gkslJumpKernel lam K ξ p.1 : ℂ) * ρ p.1 p.2 * (gkslJumpKernel lam K ξ p.2 : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hdiss.prod_right_ae] with ξ hξ
      exact (integral_prod _ hξ).symm
    have h2 :
        (∫ p : ℝ × ℝ, ∫ ξ : ℝ,
          (gkslJumpKernel lam K ξ p.1 : ℂ) * ρ p.1 p.2 * (gkslJumpKernel lam K ξ p.2 : ℂ)) =
        ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.1 p.2 := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [gkslKernelAdjointMul_apply]
      have hofReal :
          ((∫ ζ : ℝ, gkslJumpKernel lam K ζ p.1 * gkslJumpKernel lam K ζ p.2 : ℝ) : ℂ) =
            ∫ ζ : ℝ, (gkslJumpKernel lam K ζ p.1 : ℂ) * (gkslJumpKernel lam K ζ p.2 : ℂ) := by
        have hcast :
            (∫ ζ : ℝ, ((gkslJumpKernel lam K ζ p.1 * gkslJumpKernel lam K ζ p.2 : ℝ) : ℂ)) =
              ((∫ ζ : ℝ, gkslJumpKernel lam K ζ p.1 * gkslJumpKernel lam K ζ p.2 : ℝ) : ℂ) :=
          integral_ofReal
        rw [← hcast]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
        push_cast
        rfl
      rw [hofReal, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ ?_)
      ring
    have hswap_p :
        (∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.1 p.2) =
          ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1 := by
      change (∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.1 p.2
          ∂(volume.prod volume)) =
        ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1
          ∂(volume.prod volume)
      have hanticomm_symm :
          Integrable (fun p : ℝ × ℝ ↦ (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.1 p.2)
            (volume.prod volume) := by
        have hswap := hanticomm.swap
        refine hswap.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
        have hcomm : gkslKernelAdjointMul lam K p.2 p.1 = gkslKernelAdjointMul lam K p.1 p.2 := by
          simp only [gkslKernelAdjointMul_apply]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ mul_comm _ _)
        rw [hcomm]
      rw [integral_prod _ hanticomm_symm]
      conv_rhs => rw [integral_prod _ hanticomm, integral_integral_swap hanticomm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hcomm : gkslKernelAdjointMul lam K y x = gkslKernelAdjointMul lam K x y := by
        simp only [gkslKernelAdjointMul_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ ↦ mul_comm _ _)
      rw [hcomm]
    rw [h1, integral_integral_swap hdiss, h2, hswap_p]
  have hanti_eq : (∫ ξ : ℝ, antiDiag ξ) =
      ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1 := by
    have h1 : (∫ ξ : ℝ, ∫ η : ℝ, (gkslKernelAdjointMul lam K ξ η : ℂ) * ρ η ξ) =
        ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1 :=
      (integral_prod _ hanticomm).symm
    have h2 : (∫ ξ : ℝ, ∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ : ℂ)) =
        ∫ p : ℝ × ℝ, (gkslKernelAdjointMul lam K p.1 p.2 : ℂ) * ρ p.2 p.1 := by
      have hsub : (∫ ξ : ℝ, ∫ η : ℝ, ρ ξ η * (gkslKernelAdjointMul lam K η ξ : ℂ)) =
          ∫ ξ : ℝ, ∫ η : ℝ, (gkslKernelAdjointMul lam K η ξ : ℂ) * ρ ξ η := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ mul_comm _ _)
      rw [hsub, ← integral_integral_swap hanticomm]
      exact (integral_prod _ hanticomm).symm
    simp only [antiDiag]
    rw [integral_const_mul, integral_add hanti1_int hanti2_int, h1, h2]
    ring
  rw [hsand_eq, hanti_eq, sub_self]

private lemma image_sub_Ioi_zero (ξ : ℝ) :
    (fun u : ℝ ↦ ξ - u) '' Ioi 0 = Iio ξ := by
  ext ζ
  simp only [mem_image, mem_Ioi, mem_Iio]
  constructor
  · rintro ⟨u, hu, rfl⟩
    linarith
  · intro hζ
    exact ⟨ξ - ζ, sub_pos.mpr hζ, sub_sub_cancel ξ ζ⟩

/-- Second identity in the Diagonal reproduction proof sketch (line 252):
`(L^\dagger L)(\xi, \xi) = \lambda(\xi) \int_0^\infty K(u) \mathrm{d}u`, which equals `\lambda(\xi)`
when `\int_0^\infty K(u) \mathrm{d}u = 1` (`\eqref{eq:Knorm}`). -/
theorem gkslAdjointMulDiag_eq_jumpRate (lam K : ℝ → ℝ) (ξ : ℝ)
    (hlam : 0 ≤ lam ξ) (hK : ∀ u > 0, 0 ≤ K u)
    (hK_norm : (∫ u in Ioi 0, K u) = 1) :
    gkslAdjointMulDiag lam K ξ = lam ξ := by
  simp only [gkslAdjointMulDiag_apply]
  have hanti : AntitoneOn (fun u : ℝ ↦ ξ - u) (Ioi 0) := by
    intro a _ b _ hab
    linarith
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ ξ - t) (-1) (Ioi 0) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ ↦ ξ - t) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub ξ
    exact h1.hasDerivWithinAt
  have himg :=
    integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioi hderiv hanti
      (fun ζ ↦ (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - ζ))) ^ 2)
  rw [image_sub_Ioi_zero ξ] at himg
  rw [himg]
  have hcongr :
      (∫ u in Ioi 0, -(-1 : ℝ) • (Real.sqrt (lam ξ) * Real.sqrt (K (ξ - (ξ - u)))) ^ 2) =
        ∫ u in Ioi 0, lam ξ * K u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    simp only [neg_neg, one_smul, sub_sub_cancel, mul_pow,
      Real.sq_sqrt hlam, Real.sq_sqrt (hK u hu)]
  rw [hcongr, integral_const_mul, hK_norm, mul_one]

/-- **Claim (Diagonal reproduction)** (Section 5.1, lines 247–252):
Under diagonality `\rho(\eta, \eta') = p(\eta) \delta(\eta - \eta')`, the diagonal of the GKSL
dissipator `\mathcal{D}[\rho] = L \rho L^\dagger - \frac{1}{2}\{L^\dagger L, \rho\}` reproduces
the exact conservative log-size master equation right-hand side `\eqref{eq:master}`. -/
theorem gkslDiagonalDissipator_eq_logMasterRhs (lam K p : ℝ → ℝ) (ξ : ℝ)
    (hlam : ∀ η ≥ ξ, 0 ≤ lam η) (hK : ∀ u > 0, 0 ≤ K u)
    (hK_norm : (∫ u in Ioi 0, K u) = 1) :
    gkslDiagonalDissipator lam K p ξ = logMasterRhs lam K p ξ := by
  rw [gkslDiagonalDissipator_apply,
    gkslDiagonalGain_eq_gain_integral lam K p ξ (fun η hη ↦ hlam η hη.le) hK,
    gkslAdjointMulDiag_eq_jumpRate lam K ξ (hlam ξ le_rfl) hK hK_norm,
    logMasterRhs_apply]
  ring

/-- Equivalence of the diagonal GKSL evolution equation and the classical log-size master equation
`\eqref{eq:master}`. -/
theorem deriv_eq_gkslDiagonalDissipator_iff_logMasterRhs (lam K : ℝ → ℝ) (p : ℝ → ℝ → ℝ)
    (ξ t : ℝ) (hlam : ∀ η ≥ ξ, 0 ≤ lam η) (hK : ∀ u > 0, 0 ≤ K u)
    (hK_norm : (∫ u in Ioi 0, K u) = 1) :
    deriv (fun s ↦ p ξ s) t = gkslDiagonalDissipator lam K (fun η ↦ p η t) ξ ↔
      deriv (fun s ↦ p ξ s) t = logMasterRhs lam K (fun η ↦ p η t) ξ := by
  rw [gkslDiagonalDissipator_eq_logMasterRhs lam K (fun η ↦ p η t) ξ hlam hK hK_norm]

/-! ### Section 5.1: Constrained Squared-Amplitude Parameterization -/

/-- Constrained squared-amplitude jump rate `\lambda(\xi) = \alpha(\xi)^2` for inverse modeling
(Section 5.1, lines 254–255). -/
def sqAmplitudeRate (α : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (α ξ) ^ 2

theorem sqAmplitudeRate_def (α : ℝ → ℝ) :
    sqAmplitudeRate α = fun ξ ↦ (α ξ) ^ 2 := by rfl

@[simp, grind =]
theorem sqAmplitudeRate_apply (α : ℝ → ℝ) (ξ : ℝ) :
    sqAmplitudeRate α ξ = (α ξ) ^ 2 := by rfl

/-- Unconditional nonnegativity `0 \le \lambda(\xi)` of the squared-amplitude jump rate. -/
theorem sqAmplitudeRate_nonneg (α : ℝ → ℝ) (ξ : ℝ) :
    0 ≤ sqAmplitudeRate α ξ :=
  sq_nonneg (α ξ)

/-- Constrained squared-amplitude jump kernel
`K(u) = \beta(u)^2 / \int_0^\infty \beta(v)^2 \mathrm{d}v` for inverse modeling
(Section 5.1, lines 254–255). -/
noncomputable def sqAmplitudeKernel (β : ℝ → ℝ) (u : ℝ) : ℝ :=
  (β u) ^ 2 / ∫ v in Ioi 0, (β v) ^ 2

theorem sqAmplitudeKernel_def (β : ℝ → ℝ) :
    sqAmplitudeKernel β = fun u ↦ (β u) ^ 2 / ∫ v in Ioi 0, (β v) ^ 2 := by rfl

@[simp, grind =]
theorem sqAmplitudeKernel_apply (β : ℝ → ℝ) (u : ℝ) :
    sqAmplitudeKernel β u = (β u) ^ 2 / ∫ v in Ioi 0, (β v) ^ 2 := by rfl

/-- Unconditional nonnegativity `0 \le K(u)` of the squared-amplitude jump kernel. -/
theorem sqAmplitudeKernel_nonneg (β : ℝ → ℝ) (u : ℝ) :
    0 ≤ sqAmplitudeKernel β u :=
  div_nonneg (sq_nonneg (β u)) (setIntegral_nonneg measurableSet_Ioi fun v _ ↦ sq_nonneg (β v))

/-- Automatic unit normalization `\int_0^\infty K(u) \mathrm{d}u = 1` of the squared-amplitude
jump kernel whenever `\int_0^\infty \beta(v)^2 \mathrm{d}v \ne 0`. -/
theorem integral_sqAmplitudeKernel_eq_one (β : ℝ → ℝ)
    (hβ : (∫ v in Ioi 0, (β v) ^ 2) ≠ 0) :
    (∫ u in Ioi 0, sqAmplitudeKernel β u) = 1 := by
  simp only [sqAmplitudeKernel_apply]
  rw [integral_div, div_self hβ]

/-- Automatic diagonal master-equation reproduction for any squared-amplitude parameterization
`(\alpha, \beta)` with nonzero `L^2(0, \infty)` norm of `\beta`. -/
theorem gkslDiagonalDissipator_sqAmplitude_eq_logMasterRhs (α β p : ℝ → ℝ) (ξ : ℝ)
    (hβ : (∫ v in Ioi 0, (β v) ^ 2) ≠ 0) :
    gkslDiagonalDissipator (sqAmplitudeRate α) (sqAmplitudeKernel β) p ξ =
      logMasterRhs (sqAmplitudeRate α) (sqAmplitudeKernel β) p ξ :=
  gkslDiagonalDissipator_eq_logMasterRhs _ _ p ξ
    (fun η _ ↦ sqAmplitudeRate_nonneg α η)
    (fun u _ ↦ sqAmplitudeKernel_nonneg β u)
    (integral_sqAmplitudeKernel_eq_one β hβ)

/-! ### Finite-Grid `QuantumInformation.lindbladOp` Bridge -/

/-- Discrete jump matrix `L_{ij} = \sqrt{\lambda_j} \sqrt{K_{ij}}` on a finite grid `\iota`,
mapping parent index `j` to daughter index `i`. -/
noncomputable def discreteGkslJumpMatrix {ι : Type*} (lam : ι → ℝ) (K : ι → ι → ℝ) :
    Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ ((Real.sqrt (lam j) * Real.sqrt (K i j) : ℝ) : ℂ)

theorem discreteGkslJumpMatrix_def {ι : Type*} (lam : ι → ℝ) (K : ι → ι → ℝ) :
    discreteGkslJumpMatrix lam K =
      Matrix.of fun i j ↦ ((Real.sqrt (lam j) * Real.sqrt (K i j) : ℝ) : ℂ) := by
  rfl

@[simp, grind =]
theorem discreteGkslJumpMatrix_apply {ι : Type*} (lam : ι → ℝ) (K : ι → ι → ℝ) (i j : ι) :
    discreteGkslJumpMatrix lam K i j = ((Real.sqrt (lam j) * Real.sqrt (K i j) : ℝ) : ℂ) := by
  rfl

private lemma discreteGkslJumpMatrix_conjTranspose_mul_diag {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hK_norm : ∀ j, ∑ i, K i j = 1) (i : ι) :
    ((discreteGkslJumpMatrix lam K)ᴴ * discreteGkslJumpMatrix lam K) i i = (lam i : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, discreteGkslJumpMatrix_apply,
    Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  have hsum :
      (∑ k : ι,
        (Real.sqrt (lam i) * Real.sqrt (K k i)) * (Real.sqrt (lam i) * Real.sqrt (K k i))) =
      lam i := by
    have hterm :
        (∑ k : ι,
          (Real.sqrt (lam i) * Real.sqrt (K k i)) * (Real.sqrt (lam i) * Real.sqrt (K k i))) =
        ∑ k : ι, lam i * K k i := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq :
          (Real.sqrt (lam i) * Real.sqrt (K k i)) * (Real.sqrt (lam i) * Real.sqrt (K k i)) =
            (Real.sqrt (lam i) * Real.sqrt (K k i)) ^ 2 := by ring
      rw [hsq, mul_pow, Real.sq_sqrt (hlam i), Real.sq_sqrt (hK k i)]
    rw [hterm, ← Finset.mul_sum, hK_norm i, mul_one]
  rw [hsum]

/-- Canonical finite-grid diagonal reproduction theorem for `QuantumInformation.lindbladOp`:
for any finite index type `\iota`, any matrix `H_0` (including arbitrary nonzero Hermitian `H_0`),
any nonnegative jump rates `\lambda_i \ge 0`, and any column-stochastic transition kernel
`K_{ij} \ge 0` with `\sum_i K_{ij} = 1`, the diagonal of
`\mathcal{L}_{H_0, L}(\mathrm{diag}(p))` reproduces the discrete conservative master equation
`-\lambda_i p_i + \sum_j \lambda_j K_{ij} p_j`. -/
theorem lindbladOp_diagonal_reproduces_master {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H₀ : Matrix ι ι ℂ) (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hK_norm : ∀ j, ∑ i, K i j = 1)
    (p : ι → ℝ) (i : ι) :
    (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K)
      (Matrix.diagonal fun j ↦ (p j : ℂ))) i i =
        ((-lam i * p i + ∑ j, lam j * K i j * p j : ℝ) : ℂ) := by
  let L := discreteGkslJumpMatrix lam K
  let ρ : Matrix ι ι ℂ := Matrix.diagonal fun j ↦ (p j : ℂ)
  have hcomm : (-Complex.I • (H₀ * ρ - ρ * H₀)) i i = 0 := by
    simp only [ρ, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, smul_eq_mul]
    ring
  have hgain :
      (∑ _ : Unit, L * ρ * Lᴴ) i i = ((∑ j, lam j * K i j * p j : ℝ) : ℂ) := by
    simp only [Fintype.sum_unique, Matrix.mul_apply, Matrix.conjTranspose_apply, ρ, L,
      discreteGkslJumpMatrix_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsq :
        (Real.sqrt (lam j) * Real.sqrt (K i j)) * (p j) *
            (Real.sqrt (lam j) * Real.sqrt (K i j)) =
          (Real.sqrt (lam j) * Real.sqrt (K i j)) ^ 2 * p j := by ring
    rw [hsq, mul_pow, Real.sq_sqrt (hlam j), Real.sq_sqrt (hK i j)]
  have hloss :
      ((1 / 2 : ℂ) • ((∑ _ : Unit, Lᴴ * L) * ρ + ρ * (∑ _ : Unit, Lᴴ * L))) i i =
        ((lam i * p i : ℝ) : ℂ) := by
    simp only [Fintype.sum_unique, ρ, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    rw [discreteGkslJumpMatrix_conjTranspose_mul_diag lam hlam K hK hK_norm i]
    push_cast
    ring
  rw [QuantumInformation.lindbladOp_apply, Matrix.add_apply,
    QuantumInformation.lindbladian_apply, Matrix.sub_apply]
  change (-Complex.I • (H₀ * ρ - ρ * H₀)) i i +
      ((∑ _ : Unit, L * ρ * Lᴴ) i i -
        ((1 / 2 : ℂ) • ((∑ _ : Unit, Lᴴ * L) * ρ + ρ * (∑ _ : Unit, Lᴴ * L))) i i) =
    ((-lam i * p i + ∑ j, lam j * K i j * p j : ℝ) : ℂ)
  rw [hcomm, hgain, hloss]
  push_cast
  ring

/-- Trace preservation `\mathrm{Tr}(\mathcal{L}_{H_0, L}(\rho)) = 0` for the discrete GKSL jump
generator, via `QuantumInformation.trace_lindbladOp_eq_zero`. -/
theorem trace_lindbladOp_discreteGksl_eq_zero {ι : Type*} [Fintype ι]
    (H₀ : Matrix ι ι ℂ) (lam : ι → ℝ) (K : ι → ι → ℝ) (ρ : Matrix ι ι ℂ) :
    (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) ρ).trace =
      0 :=
  QuantumInformation.trace_lindbladOp_eq_zero H₀ _ ρ

/-- Hermiticity preservation for the discrete GKSL jump generator when `H_0` and `\rho` are
Hermitian, via `QuantumInformation.isHermitian_lindbladOp`. -/
theorem isHermitian_lindbladOp_discreteGksl {ι : Type*} [Fintype ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) (lam : ι → ℝ) (K : ι → ι → ℝ)
    {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (QuantumInformation.lindbladOp H₀
      (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) ρ).IsHermitian :=
  QuantumInformation.isHermitian_lindbladOp hH₀ _ hρ

/-- Exact discrete total-mass conservation
`\sum_i (-\lambda_i p_i + \sum_j \lambda_j K_{ij} p_j) = 0`
deduced directly from trace preservation of `QuantumInformation.lindbladOp`. -/
theorem sum_discreteMasterRhs_eq_zero {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (K : ι → ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (hK_norm : ∀ j, ∑ i, K i j = 1)
    (p : ι → ℝ) :
    (∑ i : ι, (-lam i * p i + ∑ j, lam j * K i j * p j)) = 0 := by
  classical
  have htr :
      (QuantumInformation.lindbladOp (0 : Matrix ι ι ℂ)
        (fun _ : Unit ↦ discreteGkslJumpMatrix lam K)
        (Matrix.diagonal fun j ↦ (p j : ℂ))).trace = 0 :=
    trace_lindbladOp_discreteGksl_eq_zero 0 lam K _
  simp only [Matrix.trace, Matrix.diag_apply,
    lindbladOp_diagonal_reproduces_master 0 lam hlam K hK hK_norm p,
    ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at htr
  exact htr

/-- Existence and uniqueness of the global solution
`\rho : \mathbb{R} \to \mathbb{C}^{\iota \times \iota}` to the finite-grid GKSL/Lindblad Cauchy
problem `\frac{\mathrm{d}\rho}{\mathrm{d}t} = -i[H_0, \rho] + \mathcal{D}[\rho]` with initial
condition `\rho(t_0) = \rho_0`, for any matrix `H_0`, jump rates `\lambda`, and jump kernel `K`. -/
theorem existsUnique_hasDerivAt_discreteGksl {ι : Type*} [Fintype ι]
    (H₀ : Matrix ι ι ℂ) (lam : ι → ℝ) (K : ι → ι → ℝ) (t₀ : ℝ) (ρ₀ : Matrix ι ι ℂ) :
    ∃! ρ : ℝ → Matrix ι ι ℂ, ρ t₀ = ρ₀ ∧
      ∀ t : ℝ, HasDerivAt ρ
        (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) (ρ t))
        t :=
  QuantumInformation.existsUnique_hasDerivAt_lindbladOp
    (H := fun _ ↦ H₀) continuous_const (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) t₀ ρ₀

/-- Forward-time preservation of `QuantumInformation.IsDensityMatrix` (positive semidefiniteness
and unit trace) along any trajectory `\rho(t)` solving the finite-grid GKSL/Lindblad equation
`\frac{\mathrm{d}\rho}{\mathrm{d}t} = -i[H_0, \rho] + \mathcal{D}[\rho]` with a Hermitian
Hamiltonian `H_0`. -/
theorem isDensityMatrix_of_hasDerivAt_discreteGksl {ι : Type*} [Fintype ι]
    {H₀ : Matrix ι ι ℂ} (hH₀ : H₀.IsHermitian) (lam : ι → ℝ) (K : ι → ι → ℝ)
    {ρ : ℝ → Matrix ι ι ℂ}
    (hρ : ∀ t : ℝ, HasDerivAt ρ
      (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) (ρ t)) t)
    {t₀ : ℝ} (h0 : QuantumInformation.IsDensityMatrix (ρ t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    QuantumInformation.IsDensityMatrix (ρ t) :=
  QuantumInformation.isDensityMatrix_of_hasDerivAt_lindbladOp
    (H := fun _ ↦ H₀) continuous_const (fun _ ↦ hH₀) hρ h0 ht

/-! ### Concrete Non-Vacuity Witnesses -/

private lemma integral_exp_neg_mul_Ioi_zero {b : ℝ} (hb : 0 < b) :
    (∫ u in Ioi (0 : ℝ), Real.exp (-b * u)) = 1 / b := by
  have hfun :
      (∫ u in Ioi (0 : ℝ), Real.exp (-b * u)) =
        ∫ u in Ioi (0 : ℝ), u ^ ((1 : ℝ) - 1) * Real.exp (-(b * u)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [sub_self, Real.rpow_zero, one_mul, neg_mul]
  rw [hfun, Real.integral_rpow_mul_exp_neg_mul_Ioi zero_lt_one hb, Real.Gamma_one, mul_one,
    Real.rpow_one]

/-- Non-vacuity witness for Section 5, exhibiting:
1. A continuous exponential jump model `\lambda(\xi) = 1`, `K(u) = \mathrm{e}^{-u}`,
   `p(\eta) = \mathrm{e}^{-\eta}` satisfying `\int_0^\infty K(u)\,\mathrm{d}u = 1` and exact
   diagonal GKSL reproduction with nonzero value `-(1 / 2 : ℝ)` at `\xi = 0`.
2. A concrete `Fin 2` `QuantumInformation.lindbladOp` model with nonzero Hermitian Hamiltonian
   `H_0 = !![1, i; -i, 2]`, `\lambda = ![1, 2]`, `K = !![1, 1/2; 0, 1/2]`, and `p = ![1/3, 2/3]`,
   reproducing the exact discrete master equation on the diagonal with zero trace. -/
theorem gksl_diagonal_reproduction_witness :
    (∃ (lam K p : ℝ → ℝ),
      (∀ η : ℝ, 0 ≤ lam η) ∧
      (∀ u : ℝ, 0 ≤ K u) ∧
      (∫ u in Ioi (0 : ℝ), K u) = 1 ∧
      gkslDiagonalDissipator lam K p 0 = logMasterRhs lam K p 0 ∧
      gkslDiagonalDissipator lam K p 0 = -(1 / 2 : ℝ)) ∧
    (∃ (H₀ : Matrix (Fin 2) (Fin 2) ℂ) (lam : Fin 2 → ℝ) (K : Fin 2 → Fin 2 → ℝ) (p : Fin 2 → ℝ),
      H₀.IsHermitian ∧
      H₀ ≠ 0 ∧
      (∀ i, 0 ≤ lam i) ∧
      (∀ i j, 0 ≤ K i j) ∧
      (∀ j, ∑ i, K i j = 1) ∧
      (∀ i,
        (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K)
          (Matrix.diagonal fun j ↦ (p j : ℂ))) i i =
            ((-lam i * p i + ∑ j, lam j * K i j * p j : ℝ) : ℂ)) ∧
      (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K)
        (Matrix.diagonal fun j ↦ (p j : ℂ))).trace = 0) := by
  have hnorm : (∫ u in Ioi (0 : ℝ), Real.exp (-u)) = 1 := by
    have h1 := integral_exp_neg_mul_Ioi_zero zero_lt_one
    simpa only [neg_one_mul, div_one] using h1
  refine ⟨?_, ?_⟩
  · refine ⟨fun _ ↦ 1, fun u ↦ Real.exp (-u), fun η ↦ Real.exp (-η),
      fun _ ↦ zero_le_one, fun u ↦ Real.exp_nonneg (-u), hnorm, ?_, ?_⟩
    · exact gkslDiagonalDissipator_eq_logMasterRhs _ _ _ 0
        (fun _ _ ↦ zero_le_one) (fun u _ ↦ Real.exp_nonneg (-u)) hnorm
    · rw [gkslDiagonalDissipator_eq_logMasterRhs _ _ _ 0
        (fun _ _ ↦ zero_le_one) (fun u _ ↦ Real.exp_nonneg (-u)) hnorm, logMasterRhs_apply]
      have hgain :
          (∫ u in Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-u) * Real.exp (-(0 + u))) = 1 / 2 := by
        have hcongr :
            (∫ u in Ioi (0 : ℝ), (1 : ℝ) * Real.exp (-u) * Real.exp (-(0 + u))) =
              ∫ u in Ioi (0 : ℝ), Real.exp (-(2 : ℝ) * u) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
          rw [one_mul, zero_add, ← Real.exp_add]
          congr 1
          ring
        rw [hcongr]
        exact integral_exp_neg_mul_Ioi_zero two_pos
      rw [hgain, neg_zero, Real.exp_zero]
      norm_num
  · let H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 2]
    let lam : Fin 2 → ℝ := ![1, 2]
    let K : Fin 2 → Fin 2 → ℝ := !![1, 1 / 2; 0, 1 / 2]
    let p : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    have hH₀ : H₀.IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [H₀]
    have hH₀_ne : H₀ ≠ 0 := by
      intro h
      have h00 := congr_fun (congr_fun h 0) 0
      simp [H₀] at h00
    have hlam : ∀ i, 0 ≤ lam i := by
      intro i
      fin_cases i <;> norm_num [lam]
    have hK : ∀ i j, 0 ≤ K i j := by
      intro i j
      fin_cases i <;> fin_cases j <;> norm_num [K]
    have hK_norm : ∀ j, ∑ i, K i j = 1 := by
      intro j
      fin_cases j <;> norm_num [Fin.sum_univ_two, K]
    refine ⟨H₀, lam, K, p, hH₀, hH₀_ne, hlam, hK, hK_norm,
      fun i ↦ lindbladOp_diagonal_reproduces_master H₀ lam hlam K hK hK_norm p i,
      trace_lindbladOp_discreteGksl_eq_zero H₀ lam K _⟩

/-- Concrete non-vacuity witness for the finite-grid density-matrix trajectory theorems
`existsUnique_hasDerivAt_discreteGksl` and `isDensityMatrix_of_hasDerivAt_discreteGksl`:
with `H_0 = !![1, i; -i, 2]`, `\lambda = ![1, 2]`, `K = !![1, 1/2; 0, 1/2]`, and initial
density matrix `\rho_0 = \mathrm{diag}(1/3, 2/3)`, there exists a unique global GKSL trajectory
`\rho : \mathbb{R} \to \mathbb{C}^{2 \times 2}` with `\rho(0) = \rho_0`, and `\rho(t)`
remains a density matrix (`QuantumInformation.IsDensityMatrix`) for all `t \ge 0`. -/
theorem discreteGksl_densityFlow_witness :
    let H₀ : Matrix (Fin 2) (Fin 2) ℂ := !![1, Complex.I; -Complex.I, 2]
    let lam : Fin 2 → ℝ := ![1, 2]
    let K : Fin 2 → Fin 2 → ℝ := !![1, 1 / 2; 0, 1 / 2]
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 / 3 : ℂ), (2 / 3 : ℂ)]
    ∃! ρ : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      ρ 0 = ρ₀ ∧
      (∀ t : ℝ, HasDerivAt ρ
        (QuantumInformation.lindbladOp H₀ (fun _ : Unit ↦ discreteGkslJumpMatrix lam K) (ρ t))
        t) ∧
      (∀ t : ℝ, 0 ≤ t → QuantumInformation.IsDensityMatrix (ρ t)) := by
  intro H₀ lam K ρ₀
  have hH₀ : H₀.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H₀]
  open scoped ComplexOrder in
  have hρ₀_psd : ρ₀.PosSemidef := by
    refine Matrix.PosSemidef.diagonal fun i ↦ ?_
    fin_cases i <;> simp [Complex.le_def]; norm_num
  have hρ₀_tr : ρ₀.trace = 1 := by
    simp only [ρ₀, Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hρ₀ : QuantumInformation.IsDensityMatrix ρ₀ := ⟨hρ₀_psd, hρ₀_tr⟩
  rcases existsUnique_hasDerivAt_discreteGksl H₀ lam K 0 ρ₀ with ⟨ρ, ⟨hinit, hode⟩, huniq⟩
  refine ⟨ρ, ⟨hinit, hode, fun t ht ↦ ?_⟩,
    fun σ ⟨hσ_init, hσ_ode, _⟩ ↦ huniq σ ⟨hσ_init, hσ_ode⟩⟩
  exact isDensityMatrix_of_hasDerivAt_discreteGksl hH₀ lam K hode (hinit.symm ▸ hρ₀) ht

end Papers.arxiv_2601_06638
