module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sherwin Kouchekian, Razvan Teodorescu, "The
   Lagrangian and symplectic structures of the Kuramoto oscillator model", arXiv:2601.00113
   (v2), https://arxiv.org/abs/2601.00113. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00113.ComplexBrackets
public import Papers.arxiv_2601_00113.Hamiltonian
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import TauCeti.RepresentationTheory.SU2.Adjoint
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Planar Perturbations, Classical Poisson Brackets, and Geometric Quantization

This module formalizes Section 3.2.3 (planar perturbation Hamiltonian around synchronization
solutions) and Section 4 (classical Poisson brackets, spin-1/2 Pauli deformation quantization, and
the semiclassical Richardson–Gaudin pairing Hamiltonian) of Kouchekian and Teodorescu
(`arXiv:2601.00113v2`).

## Main results

- `planarDual`, `meanFieldSpinHamiltonian`, `planarPerturbHamiltonian`,
  `hasDerivAt_meanFieldSpinHamiltonian_planarPerturb`, `planarPerturbHamiltonian_ferromagnetic_min`:
  Section 3.2.3 fixed-mean-field first-order planar perturbation expansion and unique ferromagnetic
  ground-state minimization at complete synchronization (`ε_j = 1`, `⟪J, σ_j*⟫ > 0`).
- `hasDerivAt_spinHamiltonian_selfConsistent_planarPerturb_eq_zero`,
  `erratum_sec323_selfConsistent_vs_meanField_counterexample`: clarifies that the self-consistent
  first-order in-plane variation of `spinHamiltonian` vanishes identically, so the linear term `h`
  corresponds to the fixed-mean-field Hamiltonian `meanFieldSpinHamiltonian`.
- `classicalPoissonBracket`, `hasDerivAt_comp_isSpinHamiltonianSolution`,
  `classicalPoissonBracket_momentumCoord_spinCoord`,
  `antisymmBracket_exp_I_eq_inner_cross_planarSpin`, `planar_canonical_bracket_identities`:
  Section 4.1 canonical Poisson bracket via `TauCeti.stdSymplecticForm_poissonBracket`, evolution
  `df/dt = {H, f}`, canonical brackets `{P_{j,α}, S_{k,β}} = δ_{jk} δ_{αβ}`, and identification
  with the Section 2.2.2 complex bracket.
- `norm_spinMeanField_le_one`, `spinMeanField_mem_convexHull`, `circle_SU2_doubleCover_SO3`:
  Section 4.2 convex-hull unit-ball containment and `S¹ ↪ SU(2) → SO(3)` via `TauCeti.SU2`.
- `spinPauliVec`, `spinPauli`, `spinPauli_mul_spinPauli`, `spinPauli_commutator`,
  `spinPauliVec_commutator`, `deformedBracket`, `spinPauli_sigma3_eigenvector_expectation`,
  `richardsonGaudinH1`, `richardsonGaudinH1_eq_andersonPairingH1`,
  `sync_meanField_cross_eq_spectrum`, `richardsonGaudinH1_rotE3_invariant`: spin-1/2 Pauli algebra
  via `TauCeti.pauli`, commutator deformation identity (`L1052`), `σ₃`-eigenvector semiclassical
  expectation, and exact identification of `Ĥ₁` with the semiclassical Richardson–Gaudin / Anderson
  pairing Hamiltonian (`L1066`–`L1068`).
-/

public section

namespace Papers.arxiv_2601_00113

open Finset Filter Set Matrix
open scoped RealInnerProductSpace ComplexConjugate

section PlanarPerturbation

/-- Dual pseudo-spin map `v ↦ e₃ × v` (`L981`), satisfying `planarDual (S × e₃) = S` on `e₃⊥`. -/
noncomputable def planarDual (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  e3.cross v

theorem planarDual_def (v : EuclideanSpace ℝ (Fin 3)) : planarDual v = e3.cross v := by rfl

/-- On planar spins `S ⊥ e₃`, `planarDual (spinDual S) = S`. -/
theorem planarDual_spinDual_of_perp {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪e3, v⟫ = 0) :
    planarDual (spinDual v) = v := by
  rw [planarDual_def, spinDual_def, EuclideanSpace.cross_anticomm e3 v,
    ← neg_one_smul ℝ (e3.cross v), EuclideanSpace.cross_smul_right, neg_one_smul,
    e3_cross_e3_cross, projE3_eq_zero_of_perp hv, zero_sub, neg_neg]

/-- Mean-field Hamiltonian with a fixed background mean field `Jext`, isolating single-spin response
around a synchronized state (`L967`–`L984`). -/
noncomputable def meanFieldSpinHamiltonian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (Jext : EuclideanSpace ℝ (Fin 3)) (x : SpinPhase N) : ℝ :=
  ∑ j : Fin N, (-(ω j / 2) * (‖x.1 j‖ ^ 2 + ‖x.2 j‖ ^ 2) +
    lam * ⟪Jext.cross (x.1 j), (x.2 j).cross (x.1 j)⟫)

theorem meanFieldSpinHamiltonian_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (Jext : EuclideanSpace ℝ (Fin 3)) (x : SpinPhase N) :
    meanFieldSpinHamiltonian N ω lam Jext x =
      ∑ j : Fin N, (-(ω j / 2) * (‖x.1 j‖ ^ 2 + ‖x.2 j‖ ^ 2) +
        lam * ⟪Jext.cross (x.1 j), (x.2 j).cross (x.1 j)⟫) := by rfl

/-- First-order planar perturbation Hamiltonian `h(σ) = -λ ∑_j ⟪J, σ_j*⟫` (`L978`), with
pseudo-spins `σ_j* = planarDual (σ_j) = e₃ × σ_j`. -/
noncomputable def planarPerturbHamiltonian (N : ℕ) (lam : ℝ)
    (J : EuclideanSpace ℝ (Fin 3)) (σ : SpinConfig N) : ℝ :=
  -lam * ∑ j : Fin N, ⟪J, planarDual (σ j)⟫

theorem planarPerturbHamiltonian_def (N : ℕ) (lam : ℝ)
    (J : EuclideanSpace ℝ (Fin 3)) (σ : SpinConfig N) :
    planarPerturbHamiltonian N lam J σ = -lam * ∑ j : Fin N, ⟪J, planarDual (σ j)⟫ := by rfl

/-- Exact polynomial expansion of `meanFieldSpinHamiltonian` under an in-plane tangent perturbation
`S_j(ε) = S_j⁰ + ε σ_j` (`σ_j = α_j (S_j⁰ × e₃)`, `L970`–`L979`): its linear coefficient in `ε` is
identically `planarPerturbHamiltonian`. -/
theorem meanFieldSpinHamiltonian_planarPerturb_eq {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S₀ : SpinConfig N} {α : Fin N → ℝ} {J : EuclideanSpace ℝ (Fin 3)}
    (hcopl : ∀ j : Fin N, ⟪e3, S₀ j⟫ = 0) (hunit : ∀ j : Fin N, ‖S₀ j‖ = 1) (ε : ℝ) :
    let σ : SpinConfig N := fun j ↦ α j • spinDual (S₀ j)
    let P₀ : SpinSpace N := WithLp.toLp 2 fun j ↦ spinDual (S₀ j)
    meanFieldSpinHamiltonian N ω lam J (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀) =
      meanFieldSpinHamiltonian N ω lam J (WithLp.toLp 2 S₀, P₀) +
        ε * planarPerturbHamiltonian N lam J σ -
        ε ^ 2 * ∑ j : Fin N, (ω j / 2) * α j ^ 2 := by
  intro σ P₀
  rw [meanFieldSpinHamiltonian_def, meanFieldSpinHamiltonian_def, planarPerturbHamiltonian_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hperp : ⟪S₀ j, σ j⟫ = 0 := by
    simp only [σ, inner_smul_right, inner_self_spinDual, mul_zero]
  have hnorm_add : ‖S₀ j + ε • σ j‖ ^ 2 = ‖S₀ j‖ ^ 2 + ε ^ 2 * α j ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, hperp, mul_zero, mul_zero, add_zero, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    have hσnorm : ‖σ j‖ = |α j| := by
      rw [show σ j = α j • spinDual (S₀ j) from rfl, norm_smul, Real.norm_eq_abs,
        norm_spinDual_of_perp (hcopl j), hunit j, mul_one]
    rw [hσnorm, sq_abs]
  have hPcross0 : (P₀ j).cross (S₀ j) = e3 := by
    rw [show P₀ j = spinDual (S₀ j) from rfl, spinDual_cross_self_of_perp (hcopl j), hunit j,
      one_pow, one_smul]
  have hPcross : (P₀ j).cross (S₀ j + ε • σ j) = e3 := by
    have hPσ : (P₀ j).cross (σ j) = 0 := by
      simp only [P₀, σ, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero]
    rw [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right, hPcross0, hPσ, smul_zero,
      add_zero]
  have hcrossJ : ⟪J.cross (S₀ j + ε • σ j), e3⟫ =
      ⟪J.cross (S₀ j), e3⟫ - ε * ⟪J, planarDual (σ j)⟫ := by
    rw [EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right, inner_add_left,
      real_inner_smul_left]
    have hcyc : ⟪J.cross (σ j), e3⟫ = -⟪J, planarDual (σ j)⟫ := by
      rw [real_inner_comm, ← inner_e3_cross_eq_inner_cross, inner_e3_cross_skew,
        planarDual_def, real_inner_comm]
    rw [hcyc]; ring
  change -(ω j / 2) * (‖S₀ j + ε • σ j‖ ^ 2 + ‖P₀ j‖ ^ 2) +
      lam * ⟪J.cross (S₀ j + ε • σ j), (P₀ j).cross (S₀ j + ε • σ j)⟫ = _
  rw [hnorm_add, hPcross, hPcross0, hcrossJ]
  ring

/-- Derivative form of the Section 3.2.3 fixed-mean-field linear expansion (`L977`–`L978`):
`d/dε |_{ε=0} H_mf(S⁰ + ε σ, P⁰; J) = h(σ)`. -/
theorem hasDerivAt_meanFieldSpinHamiltonian_planarPerturb {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S₀ : SpinConfig N} {α : Fin N → ℝ} {J : EuclideanSpace ℝ (Fin 3)}
    (hcopl : ∀ j : Fin N, ⟪e3, S₀ j⟫ = 0) (hunit : ∀ j : Fin N, ‖S₀ j‖ = 1) :
    let σ : SpinConfig N := fun j ↦ α j • spinDual (S₀ j)
    let P₀ : SpinSpace N := WithLp.toLp 2 fun j ↦ spinDual (S₀ j)
    HasDerivAt (fun ε : ℝ ↦ meanFieldSpinHamiltonian N ω lam J
        (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀))
      (planarPerturbHamiltonian N lam J σ) 0 := by
  intro σ P₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ meanFieldSpinHamiltonian N ω lam J (WithLp.toLp 2 S₀, P₀) +
      ε * planarPerturbHamiltonian N lam J σ) (planarPerturbHamiltonian N lam J σ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (planarPerturbHamiltonian N lam J σ)).const_add
      (meanFieldSpinHamiltonian N ω lam J (WithLp.toLp 2 S₀, P₀))
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * ∑ j : Fin N, (ω j / 2) * α j ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∑ j : Fin N, (ω j / 2) * α j ^ 2)
  have hsub : HasDerivAt (fun ε : ℝ ↦ meanFieldSpinHamiltonian N ω lam J (WithLp.toLp 2 S₀, P₀) +
      ε * planarPerturbHamiltonian N lam J σ - ε ^ 2 * ∑ j : Fin N, (ω j / 2) * α j ^ 2)
      (planarPerturbHamiltonian N lam J σ) 0 := by
    simpa only [sub_zero] using h1.fun_sub h2
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ε ↦ meanFieldSpinHamiltonian_planarPerturb_eq hcopl hunit ε)

/-- Angular evaluation of `planarPerturbHamiltonian` for `J = r • planarSpin θ₀`,
`S₀ j = planarSpin (θ j)`, and `σ_j = α_j (S₀ j × e₃)`. -/
theorem planarPerturbHamiltonian_planarSpin {N : ℕ} (lam r θ₀ : ℝ) (θ α : Fin N → ℝ) :
    planarPerturbHamiltonian N lam (r • planarSpin θ₀)
      (fun j ↦ α j • spinDual (planarSpin (θ j))) =
      -lam * r * ∑ j : Fin N, α j * Real.cos (θ j - θ₀) := by
  rw [planarPerturbHamiltonian_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [planarDual_def, EuclideanSpace.cross_smul_right, ← planarDual_def,
    planarDual_spinDual_of_perp (inner_e3_planarSpin (θ j)), inner_smul_right, real_inner_comm,
    inner_planarSpin_planarSpin]
  ring

/-- Ferromagnetic ground-state minimization of the first-order planar perturbation Hamiltonian
(`L981`–`L984`): for `λ > 0`, `|J| > 0`, positive perturbation amplitudes `α_j > 0`, and sector
magnitudes `c_j > 0` (`cos φ_j = ε_j c_j`), `h` is minimized uniquely at the complete
synchronization state `ε_j = 1` for all `j` (equivalently `⟪J, σ_j*⟫ > 0` for all `j`). -/
theorem planarPerturbHamiltonian_ferromagnetic_min {N : ℕ} {lam r : ℝ} {α c ε : Fin N → ℝ}
    (hlam : 0 < lam) (hr : 0 < r) (hα : ∀ j : Fin N, 0 < α j) (hc : ∀ j : Fin N, 0 < c j)
    (hε : ∀ j : Fin N, ε j = 1 ∨ ε j = -1) :
    -lam * r * ∑ j : Fin N, α j * c j ≤ -lam * r * ∑ j : Fin N, α j * (ε j * c j) ∧
    (-lam * r * ∑ j : Fin N, α j * c j = -lam * r * ∑ j : Fin N, α j * (ε j * c j) ↔
      ∀ j : Fin N, ε j = 1) := by
  have hterm_le : ∀ j : Fin N, α j * (ε j * c j) ≤ α j * c j := fun j ↦ by
    rcases hε j with h1 | h1
    · rw [h1, one_mul]
    · rw [h1]; nlinarith [hα j, hc j]
  have hsum_le : ∑ j : Fin N, α j * (ε j * c j) ≤ ∑ j : Fin N, α j * c j :=
    Finset.sum_le_sum fun j _ ↦ hterm_le j
  have hlr : 0 < lam * r := mul_pos hlam hr
  refine ⟨by nlinarith, ⟨fun heq j ↦ ?_, fun hall ↦ by simp [hall]⟩⟩
  have hsum_eq : ∑ k : Fin N, α k * (ε k * c k) = ∑ k : Fin N, α k * c k := by nlinarith
  have hdiff0 : ∑ k : Fin N, (α k * c k - α k * (ε k * c k)) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sub_nonneg.mpr (hterm_le k))).mp
    hdiff0 j (Finset.mem_univ j)
  rcases hε j with h1 | h1
  · exact h1
  · exfalso; rw [h1] at hterm0; nlinarith [hα j, hc j]

private noncomputable def toSpinSpaceCLM' (N : ℕ) : SpinConfig N →L[ℝ] SpinSpace N :=
  (WithLp.linearEquiv 2 ℝ (SpinConfig N)).symm.toContinuousLinearMap

/-- Self-consistent variation note for Section 3.2.3 (`L977`): when the mean field `J(S)` is also
perturbed self-consistently inside `spinHamiltonian` (keeping `P₀ = S₀ × e₃` fixed), the exact
first-order in-plane tangent variation vanishes identically because `∇_{S_j} H ∥ S_j⁰ ⊥ σ_j`. -/
theorem hasDerivAt_spinHamiltonian_selfConsistent_planarPerturb_eq_zero {N : ℕ}
    {ω : Fin N → ℝ} {lam : ℝ} {S₀ : SpinConfig N} {α : Fin N → ℝ}
    (hcopl : ∀ j : Fin N, ⟪e3, S₀ j⟫ = 0) (hunit : ∀ j : Fin N, ‖S₀ j‖ = 1) :
    let σ : SpinConfig N := fun j ↦ α j • spinDual (S₀ j)
    let P₀ : SpinSpace N := WithLp.toLp 2 fun j ↦ spinDual (S₀ j)
    HasDerivAt (fun ε : ℝ ↦ spinHamiltonian N ω lam (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀))
      0 0 := by
  intro σ P₀
  let path : ℝ → SpinPhase N := fun ε ↦ (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀)
  have hpath : HasDerivAt path (WithLp.toLp 2 σ, (0 : SpinSpace N)) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ ↦ WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j))
        (WithLp.toLp 2 σ) 0 := by
      have hpi : HasDerivAt (fun ε : ℝ ↦ fun j : Fin N ↦ S₀ j + ε • σ j) σ 0 :=
        hasDerivAt_pi.mpr fun j ↦ by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (σ j)).const_add (S₀ j)
      change HasDerivAt (⇑(toSpinSpaceCLM' N) ∘ fun ε j ↦ S₀ j + ε • σ j) _ 0
      exact (toSpinSpaceCLM' N).hasFDerivAt.comp_hasDerivAt 0 hpi
    exact h1.prodMk (hasDerivAt_const (0 : ℝ) P₀)
  have hpath0 : path 0 = (WithLp.toLp 2 S₀, P₀) :=
    Prod.ext (PiLp.ext fun j ↦ by simp [path]) rfl
  have hcomp := (hasFDerivAt_spinHamiltonian N ω lam (path 0)).comp_hasDerivAt 0 hpath
  have hval : ((innerSL ℝ (spinHamiltonianGradS N ω lam (path 0))).coprod
      (innerSL ℝ (spinHamiltonianGradP N ω lam (path 0))))
      (WithLp.toLp 2 σ, (0 : SpinSpace N)) = 0 := by
    rw [hpath0]
    simp only [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_zero_right, add_zero,
      inner_spinSpace_eq_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hgradS : spinHamiltonianGradS N ω lam (WithLp.toLp 2 S₀, P₀) j =
        -(spinDual (spinRHS N ω lam S₀ j)) := by
      rw [← neg_neg (spinHamiltonianGradS N ω lam (WithLp.toLp 2 S₀, P₀) j),
        neg_spinHamiltonianGradS_eq_spinDual_spinRHS_of_planar_unit (ω := ω)
          (lam := lam) (S := WithLp.toLp 2 S₀) (P := P₀) hcopl hunit (fun _ ↦ rfl) j]
    have hpar : spinDual (spinRHS N ω lam S₀ j) =
        (ω j - lam * ⟪spinMeanField N S₀, spinDual (S₀ j)⟫) • S₀ j := by
      rw [spinDual_def, EuclideanSpace.cross_anticomm e3 (spinRHS N ω lam S₀ j), spinRHS_def,
        EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
        EuclideanSpace.cross_smul_right, e3_cross_e3_cross, projE3_eq_zero_of_perp (hcopl j),
        zero_sub, smul_neg]
      have hterm2 : e3.cross ((S₀ j).cross ((spinMeanField N S₀).cross (S₀ j))) =
          ⟪spinMeanField N S₀, spinDual (S₀ j)⟫ • S₀ j := by
        rw [EuclideanSpace.cross_cross_right, hcopl j, zero_smul, sub_zero,
          ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
          EuclideanSpace.tripleProd_def, ← spinDual_def]
      rw [hterm2, smul_smul, sub_smul]; abel
    rw [hgradS, hpar, inner_neg_left, real_inner_smul_left]
    change -(_ * ⟪S₀ j, α j • spinDual (S₀ j)⟫) = 0
    rw [inner_smul_right, inner_self_spinDual, mul_zero, mul_zero, neg_zero]
  rw [hval] at hcomp
  change HasDerivAt (spinHamiltonian N ω lam ∘ path) 0 0
  exact hcomp

/-- Concrete non-degenerate comparison for Section 3.2.3 (`L977`–`L978`): at `N = 2`, `ω = ![1, 1]`,
`λ = 1`, `S₀ = ![e₁, e₁]`, `α = ![1, 1]`, the fixed-mean-field first-order derivative is
`h(σ) = -2 ≠ 0`, whereas the self-consistent derivative of `spinHamiltonian` is `0`. -/
theorem erratum_sec323_selfConsistent_vs_meanField_counterexample :
    let ω : Fin 2 → ℝ := ![1, 1]
    let S₀ : SpinConfig 2 := ![planarSpin 0, planarSpin 0]
    let α : Fin 2 → ℝ := ![1, 1]
    let σ : SpinConfig 2 := fun j ↦ α j • spinDual (S₀ j)
    let P₀ : SpinSpace 2 := WithLp.toLp 2 fun j ↦ spinDual (S₀ j)
    let J₀ : EuclideanSpace ℝ (Fin 3) := spinMeanField 2 S₀
    HasDerivAt (fun ε : ℝ ↦ meanFieldSpinHamiltonian 2 ω 1 J₀
        (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀)) (-2 : ℝ) 0 ∧
    HasDerivAt (fun ε : ℝ ↦ spinHamiltonian 2 ω 1
        (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀)) 0 0 := by
  intro ω S₀ α σ P₀ J₀
  have hcopl : ∀ j : Fin 2, ⟪e3, S₀ j⟫ = 0 := fun j ↦ by fin_cases j <;> simp [S₀]
  have hunit : ∀ j : Fin 2, ‖S₀ j‖ = 1 := fun j ↦ by fin_cases j <;> simp [S₀]
  have hJ0 : J₀ = (1 : ℝ) • planarSpin 0 := by
    rw [show J₀ = spinMeanField 2 S₀ from rfl, spinMeanField_def, Fin.sum_univ_two]
    simp only [S₀, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    module
  have hh : planarPerturbHamiltonian 2 1 J₀ σ = -2 := by
    have hS0eq : S₀ = fun j : Fin 2 ↦ planarSpin (0 : ℝ) := funext fun j ↦ by fin_cases j <;> rfl
    have hσeq : σ = fun j : Fin 2 ↦ α j • spinDual (planarSpin (0 : ℝ)) :=
      funext fun j ↦ by simp [σ, hS0eq]
    rw [hJ0, hσeq, planarPerturbHamiltonian_planarSpin, Fin.sum_univ_two]
    simp [α]; norm_num
  refine ⟨?_, hasDerivAt_spinHamiltonian_selfConsistent_planarPerturb_eq_zero hcopl hunit⟩
  have h := hasDerivAt_meanFieldSpinHamiltonian_planarPerturb (ω := ω) (lam := 1)
    (α := α) (J := J₀) hcopl hunit
  change HasDerivAt (fun ε : ℝ ↦ meanFieldSpinHamiltonian 2 ω 1 J₀
    (WithLp.toLp 2 (fun j ↦ S₀ j + ε • σ j), P₀)) (planarPerturbHamiltonian 2 1 J₀ σ) 0 at h
  rwa [hh] at h

end PlanarPerturbation

section ClassicalPoissonBracket

/-- Classical Poisson bracket `{F, G} = ∑_j (⟪∇_{P_j} F, ∇_{S_j} G⟫ - ⟪∇_{P_j} G, ∇_{S_j} F⟫)`
(`L1014`–`L1016`), directly realized as `(spinSymplecticForm N).poissonBracket G F` on
`TauCeti.stdSymplecticForm`. -/
noncomputable def classicalPoissonBracket (N : ℕ) (F G : SpinPhase N → ℝ) (x : SpinPhase N) : ℝ :=
  (spinSymplecticForm N).poissonBracket G F x

theorem classicalPoissonBracket_def (N : ℕ) (F G : SpinPhase N → ℝ) (x : SpinPhase N) :
    classicalPoissonBracket N F G x = (spinSymplecticForm N).poissonBracket G F x := by rfl

/-- Skew-symmetry of `classicalPoissonBracket`. -/
theorem classicalPoissonBracket_skew (N : ℕ) (F G : SpinPhase N → ℝ) (x : SpinPhase N) :
    classicalPoissonBracket N F G x = -classicalPoissonBracket N G F x := by
  rw [classicalPoissonBracket_def, classicalPoissonBracket_def,
    ← TauCeti.SymplecticForm.neg_poissonBracket]

/-- Self-bracket vanishes identically. -/
theorem classicalPoissonBracket_self (N : ℕ) (F : SpinPhase N → ℝ) (x : SpinPhase N) :
    classicalPoissonBracket N F F x = 0 :=
  (spinSymplecticForm N).poissonBracket_self F x

/-- Explicit coordinate-gradient formula (`L1014`–`L1016`) via
`TauCeti.stdSymplecticForm_poissonBracket`. -/
theorem classicalPoissonBracket_eq_sum_inner {N : ℕ} {F G : SpinPhase N → ℝ} {x : SpinPhase N}
    {a b c d : SpinSpace N}
    (hF : HasFDerivAt F ((innerSL ℝ a).coprod (innerSL ℝ b)) x)
    (hG : HasFDerivAt G ((innerSL ℝ c).coprod (innerSL ℝ d)) x) :
    classicalPoissonBracket N F G x = ∑ j : Fin N, (⟪b j, c j⟫ - ⟪d j, a j⟫) := by
  rw [classicalPoissonBracket_def, spinSymplecticForm_def,
    TauCeti.stdSymplecticForm_poissonBracket hG hF, inner_spinSpace_eq_sum, inner_spinSpace_eq_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm (c j) (b j)]

/-- Evolution of any observable along a Hamiltonian trajectory (`L1014`):
`d/dt f(γ(t)) = {H, f}(γ(t))`. -/
theorem hasDerivAt_comp_isSpinHamiltonianSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {γ : ℝ → SpinPhase N} {f : SpinPhase N → ℝ} {t : ℝ}
    (hγ : IsSpinHamiltonianSolution N ω lam γ) (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (fun s ↦ f (γ s))
      (classicalPoissonBracket N (spinHamiltonian N ω lam) f (γ t)) t := by
  rw [classicalPoissonBracket_def, TauCeti.SymplecticForm.poissonBracket_eq_fderiv]
  have hγt : HasDerivAt γ
      ((spinSymplecticForm N).hamiltonianVectorField (spinHamiltonian N ω lam) (γ t)) t := by
    rw [hamiltonianVectorField_spinHamiltonian]
    have ⟨h1, h2⟩ := (isSpinHamiltonianSolution_iff N ω lam γ).mp hγ t
    exact h1.prodMk h2
  exact hf.hasFDerivAt.comp_hasDerivAt t hγt

/-- Spin position coordinate functional `(S, P) ↦ S_{j, α}`. -/
def spinCoord {N : ℕ} (j : Fin N) (α : Fin 3) (x : SpinPhase N) : ℝ := x.1 j α

/-- Canonical momentum coordinate functional `(S, P) ↦ P_{j, α}`. -/
def momentumCoord {N : ℕ} (j : Fin N) (α : Fin 3) (x : SpinPhase N) : ℝ := x.2 j α

private noncomputable def basisSpinSpace (N : ℕ) (j : Fin N) (α : Fin 3) : SpinSpace N :=
  WithLp.toLp 2 (Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j
    (EuclideanSpace.single α (1 : ℝ)))

private theorem inner_basisSpinSpace {N : ℕ} (j : Fin N) (α : Fin 3) (u : SpinSpace N) :
    ⟪basisSpinSpace N j α, u⟫ = u j α := by
  rw [inner_spinSpace_eq_sum, Finset.sum_eq_single j]
  · simp [basisSpinSpace, EuclideanSpace.inner_single_left]
  · intro k _ hkj; simp [basisSpinSpace, hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

private theorem hasFDerivAt_spinCoord {N : ℕ} (j : Fin N) (α : Fin 3) (x : SpinPhase N) :
    HasFDerivAt (spinCoord j α)
      ((innerSL ℝ (basisSpinSpace N j α)).coprod (innerSL ℝ (0 : SpinSpace N))) x := by
  have heq : spinCoord j α =
      ⇑((innerSL ℝ (basisSpinSpace N j α)).coprod (innerSL ℝ (0 : SpinSpace N))) :=
    funext fun y ↦ by
      simp [spinCoord, ContinuousLinearMap.coprod_apply, innerSL_apply_apply, inner_basisSpinSpace]
  rw [heq]; exact ContinuousLinearMap.hasFDerivAt _

private theorem hasFDerivAt_momentumCoord {N : ℕ} (j : Fin N) (α : Fin 3) (x : SpinPhase N) :
    HasFDerivAt (momentumCoord j α)
      ((innerSL ℝ (0 : SpinSpace N)).coprod (innerSL ℝ (basisSpinSpace N j α))) x := by
  have heq : momentumCoord j α =
      ⇑((innerSL ℝ (0 : SpinSpace N)).coprod (innerSL ℝ (basisSpinSpace N j α))) :=
    funext fun y ↦ by
      simp [momentumCoord, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
        inner_basisSpinSpace]
  rw [heq]; exact ContinuousLinearMap.hasFDerivAt _

/-- Canonical Poisson bracket relations (`L1022`): `{P_{j,α}, S_{k,β}} = δ_{jk} δ_{αβ}`. -/
theorem classicalPoissonBracket_momentumCoord_spinCoord {N : ℕ} (j k : Fin N) (α β : Fin 3)
    (x : SpinPhase N) :
    classicalPoissonBracket N (momentumCoord j α) (spinCoord k β) x =
      if j = k ∧ α = β then 1 else 0 := by
  rw [classicalPoissonBracket_eq_sum_inner (hasFDerivAt_momentumCoord j α x)
    (hasFDerivAt_spinCoord k β x)]
  simp only [PiLp.zero_apply, inner_zero_right, sub_zero]
  rw [← inner_spinSpace_eq_sum, inner_basisSpinSpace]
  by_cases hjk : j = k
  · subst hjk
    by_cases hαβ : α = β
    · subst hαβ; simp [basisSpinSpace]
    · simp [basisSpinSpace, EuclideanSpace.single, hαβ]
  · simp [basisSpinSpace, hjk]

/-- Position coordinates Poisson-commute: `{S_{j,α}, S_{k,β}} = 0`. -/
theorem classicalPoissonBracket_spinCoord_spinCoord {N : ℕ} (j k : Fin N) (α β : Fin 3)
    (x : SpinPhase N) :
    classicalPoissonBracket N (spinCoord j α) (spinCoord k β) x = 0 := by
  rw [classicalPoissonBracket_eq_sum_inner (hasFDerivAt_spinCoord j α x)
    (hasFDerivAt_spinCoord k β x)]
  simp

/-- Momentum coordinates Poisson-commute: `{P_{j,α}, P_{k,β}} = 0`. -/
theorem classicalPoissonBracket_momentumCoord_momentumCoord {N : ℕ} (j k : Fin N) (α β : Fin 3)
    (x : SpinPhase N) :
    classicalPoissonBracket N (momentumCoord j α) (momentumCoord k β) x = 0 := by
  rw [classicalPoissonBracket_eq_sum_inner (hasFDerivAt_momentumCoord j α x)
    (hasFDerivAt_momentumCoord k β x)]
  simp

/-- Identification of the Section 2.2.2 complex bracket `[e^{iα}, e^{iβ}]` with the planar vector
triple product `⟪e₃, v × u⟫` (`L1028`). -/
theorem antisymmBracket_exp_I_eq_inner_cross_planarSpin (α β : ℝ) :
    antisymmBracket (Complex.exp (Complex.I * (α : ℂ))) (Complex.exp (Complex.I * (β : ℂ))) =
      Real.sin (α - β) ∧
    Real.sin (α - β) = ⟪e3, (planarSpin β).cross (planarSpin α)⟫ := by
  refine ⟨antisymmBracket_exp_I α β, ?_⟩
  rw [planarSpin_cross_planarSpin, inner_smul_right, real_inner_self_eq_norm_sq, norm_e3, one_pow,
    mul_one, ← Real.sin_neg, neg_sub]

/-- Phase-shift representation of the canonical momentum on the unit circle (`L1031`):
`P_j = S_j × e₃ = ⟨cos(θ_j - π/2), sin(θ_j - π/2), 0⟩`. -/
theorem spinDual_planarSpin_eq_shift (θ : ℝ) :
    spinDual (planarSpin θ) = planarSpin (θ - Real.pi / 2) := by
  ext i
  rw [spinDual_def, cross_e3, planarSpin_def]
  fin_cases i
  · simp [Real.cos_sub]
  · simp [Real.sin_sub]
  · simp

/-- Planar unit-circle bracket identity (`L1034`):
`⟪e₃, P_j × S_j⟫ = 1 = sin(π / 2) = [e^{i θ_j}, e^{i (θ_j - π / 2)}]`. -/
theorem planar_canonical_bracket_identities (θ : ℝ) :
    ⟪e3, (spinDual (planarSpin θ)).cross (planarSpin θ)⟫ = 1 ∧
    Real.sin (Real.pi / 2) = 1 ∧
    antisymmBracket (Complex.exp (Complex.I * (θ : ℂ)))
      (Complex.exp (Complex.I * ((θ - Real.pi / 2 : ℝ) : ℂ))) = 1 := by
  refine ⟨?_, Real.sin_pi_div_two, ?_⟩
  · rw [spinDual_cross_self_of_perp (inner_e3_planarSpin θ), norm_planarSpin, one_pow, one_smul,
      real_inner_self_eq_norm_sq, norm_e3, one_pow]
  · rw [antisymmBracket_exp_I, show θ - (θ - Real.pi / 2) = Real.pi / 2 by ring,
      Real.sin_pi_div_two]

end ClassicalPoissonBracket

section PauliDeformationAndRichardsonGaudin

/-- The mean-field spin `J = (1/N) ∑ S_k` stays inside the closed unit ball `B̄₃` whenever all
classical spins lie in `B̄₃` (`L1039`). -/
theorem norm_spinMeanField_le_one {N : ℕ} {S : SpinConfig N} (hS : ∀ j : Fin N, ‖S j‖ ≤ 1) :
    ‖spinMeanField N S‖ ≤ 1 := by
  rw [spinMeanField_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
    have hsum : ‖∑ k : Fin N, S k‖ ≤ (N : ℝ) := by
      calc ‖∑ k : Fin N, S k‖ ≤ ∑ k : Fin N, ‖S k‖ := norm_sum_le _ _
        _ ≤ ∑ _k : Fin N, (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ hS k
        _ = (N : ℝ) := by simp
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNposR.le)
    rwa [inv_mul_cancel₀ hNposR.ne'] at hmul

/-- For `N > 0`, the mean-field spin `J` belongs to the convex hull of `{S_1, …, S_N}` (`L429`,
`L1039`). -/
theorem spinMeanField_mem_convexHull {N : ℕ} (hN : 0 < N) (S : SpinConfig N) :
    spinMeanField N S ∈ convexHull ℝ (Set.range S) := by
  have hNposR : (0 : ℝ) < N := by exact_mod_cast hN
  have hsumw : (0 : ℝ) < ∑ _j : Fin N, (N : ℝ)⁻¹ := by
    simp [hNposR.ne']
  have hcm := Finset.centerMass_mem_convexHull (Finset.univ : Finset (Fin N))
    (w := fun _ : Fin N ↦ (N : ℝ)⁻¹)
    (fun _ _ ↦ inv_nonneg.mpr hNposR.le) hsumw (z := S)
    (fun j _ ↦ Set.mem_range_self j)
  have heq : (Finset.univ : Finset (Fin N)).centerMass (fun _ ↦ (N : ℝ)⁻¹) S =
      spinMeanField N S := by
    simp [Finset.centerMass, spinMeanField_def, hNposR.ne', Finset.smul_sum]
  rwa [heq] at hcm

/-- Canonical embedding `S¹ ↪ SU(2)` and double cover `SU(2) → SO(3)` (`L1039`) realized via
`TauCeti.SU2`. -/
theorem circle_SU2_doubleCover_SO3 :
    Function.Injective TauCeti.SU2.torusHom ∧
    IsCoveringMap TauCeti.SU2.toSO3 ∧
    (∀ g : TauCeti.SU2, TauCeti.SU2.toSO3 g = 1 ↔
      (g : Matrix (Fin 2) (Fin 2) ℂ) = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℂ) = -1) :=
  ⟨TauCeti.SU2.torusHom_injective, TauCeti.SU2.isCoveringMap_toSO3, TauCeti.SU2.toSO3_eq_one_iff⟩

/-- Spin-1/2 Pauli linear map `a ↦ a · σ = (1/2) TauCeti.pauli(a)` normalized to `L1043`–`L1044`. -/
noncomputable def spinPauliVec (a : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • TauCeti.pauli (WithLp.ofLp a)

theorem spinPauliVec_def (a : EuclideanSpace ℝ (Fin 3)) :
    spinPauliVec a = (1 / 2 : ℂ) • TauCeti.pauli (WithLp.ofLp a) := by rfl

/-- Spin-1/2 Pauli generators `σ_α` (`α = 0, 1, 2`) normalized to `L1043`–`L1044`. -/
noncomputable def spinPauli (α : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  spinPauliVec (EuclideanSpace.single α (1 : ℝ))

theorem spinPauli_def (α : Fin 3) :
    spinPauli α = spinPauliVec (EuclideanSpace.single α (1 : ℝ)) := by rfl

/-- Levi-Civita tensor `ε_{αβγ} = ⟪e_α, e_β × e_γ⟫` on `Fin 3`. -/
noncomputable def leviCivita3 (α β γ : Fin 3) : ℝ :=
  ⟪EuclideanSpace.single α (1 : ℝ),
    (EuclideanSpace.single β (1 : ℝ)).cross (EuclideanSpace.single γ (1 : ℝ))⟫

theorem leviCivita3_def (α β γ : Fin 3) :
    leviCivita3 α β γ =
      ⟪EuclideanSpace.single α (1 : ℝ),
        (EuclideanSpace.single β (1 : ℝ)).cross (EuclideanSpace.single γ (1 : ℝ))⟫ := by rfl

/-- Vector multiplication formula for spin-1/2 Pauli operators:
`(a · σ)(b · σ) = (1/4)(a · b) I + (i/2)(a × b) · σ`. -/
theorem spinPauliVec_mul_spinPauliVec (a b : EuclideanSpace ℝ (Fin 3)) :
    spinPauliVec a * spinPauliVec b =
      (((1 / 4 : ℝ) * ⟪a, b⟫ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I / 2) • spinPauliVec (a.cross b) := by
  have hdot : (WithLp.ofLp a) ⬝ᵥ (WithLp.ofLp b) = ⟪a, b⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [dotProduct, Fin.sum_univ_three]
  have hcross : WithLp.ofLp (a.cross b) = (WithLp.ofLp a) ⨯₃ (WithLp.ofLp b) := by
    ext i; rw [EuclideanSpace.cross_def]
  rw [spinPauliVec_def, spinPauliVec_def, spinPauliVec_def, smul_mul_smul_comm,
    TauCeti.pauli_mul_pauli, hdot, hcross, smul_add, smul_smul, smul_smul, smul_smul]
  congr 1
  · congr 1; push_cast; ring
  · congr 1; ring

/-- Exact commutator identity (`L1052`):
`[a · σ, b · σ] = 2 (a · σ)(b · σ) - (1/2)(a · b) I = i (a × b) · σ`. -/
theorem spinPauliVec_commutator (a b : EuclideanSpace ℝ (Fin 3)) :
    spinPauliVec a * spinPauliVec b - spinPauliVec b * spinPauliVec a =
      (2 : ℂ) • (spinPauliVec a * spinPauliVec b) -
        (((1 / 2 : ℝ) * ⟪a, b⟫ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    spinPauliVec a * spinPauliVec b - spinPauliVec b * spinPauliVec a =
      Complex.I • spinPauliVec (a.cross b) := by
  have hcomm : spinPauliVec a * spinPauliVec b - spinPauliVec b * spinPauliVec a =
      Complex.I • spinPauliVec (a.cross b) := by
    rw [spinPauliVec_mul_spinPauliVec, spinPauliVec_mul_spinPauliVec, real_inner_comm b a,
      EuclideanSpace.cross_anticomm a b]
    have hneg : spinPauliVec (-(a.cross b)) = -spinPauliVec (a.cross b) := by
      rw [spinPauliVec_def, spinPauliVec_def, show WithLp.ofLp (-(a.cross b)) =
        -(WithLp.ofLp (a.cross b)) from rfl, map_neg, smul_neg]
    rw [hneg, smul_neg, sub_eq_add_neg, neg_add, neg_neg]
    calc _ = ((Complex.I / 2) + (Complex.I / 2)) • spinPauliVec (a.cross b) := by
          rw [add_smul]; abel
      _ = Complex.I • spinPauliVec (a.cross b) := by congr 1; ring
  refine ⟨?_, hcomm⟩
  rw [hcomm, spinPauliVec_mul_spinPauliVec, smul_add, smul_smul, smul_smul]
  have h1 : (2 : ℂ) * (((1 / 4 : ℝ) * ⟪a, b⟫ : ℝ) : ℂ) = (((1 / 2 : ℝ) * ⟪a, b⟫ : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : (2 : ℂ) * (Complex.I / 2) = Complex.I := by ring
  rw [h1, h2, add_sub_cancel_left]

private theorem spinPauliVec_eq_sum (a : EuclideanSpace ℝ (Fin 3)) :
    spinPauliVec a = ∑ γ : Fin 3, (a γ : ℂ) • spinPauli γ := by
  have ha : a = ∑ γ : Fin 3, (a γ) • EuclideanSpace.single γ (1 : ℝ) := by
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  conv_lhs => rw [ha]
  rw [spinPauliVec_def]
  have hlin : WithLp.ofLp (∑ γ : Fin 3, (a γ) • EuclideanSpace.single γ (1 : ℝ)) =
      ∑ γ : Fin 3, (a γ) • WithLp.ofLp (EuclideanSpace.single γ (1 : ℝ)) := by
    ext i; simp
  rw [hlin, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [LinearMap.map_smul, spinPauli_def, spinPauliVec_def, smul_comm]
  ext i j
  simp [Complex.real_smul]

/-- Componentwise spin-1/2 Pauli multiplication law (`L1043`):
`σ_α σ_β = (1/4) δ_{αβ} I + (i/2) ∑_γ ε_{αβγ} σ_γ`. -/
theorem spinPauli_mul_spinPauli (α β : Fin 3) :
    spinPauli α * spinPauli β =
      (if α = β then (1 / 4 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (Complex.I / 2) • ∑ γ : Fin 3, (leviCivita3 α β γ : ℂ) • spinPauli γ := by
  rw [spinPauli_def, spinPauli_def, spinPauliVec_mul_spinPauliVec, spinPauliVec_eq_sum]
  congr 1
  · congr 1
    rw [EuclideanSpace.inner_single_left]
    by_cases h : α = β
    · subst h; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, h]
  · congr 1
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    congr 1
    have hcoord : ((EuclideanSpace.single α (1 : ℝ)).cross (EuclideanSpace.single β (1 : ℝ))) γ =
        leviCivita3 α β γ := by
      rw [leviCivita3_def, ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
        EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_def,
        EuclideanSpace.inner_single_left]
      simp
    rw [hcoord]

/-- Componentwise `su(2)` Lie bracket (`L1044`):
`[σ_α, σ_β] = i ∑_γ ε_{αβγ} σ_γ`. -/
theorem spinPauli_commutator (α β : Fin 3) :
    spinPauli α * spinPauli β - spinPauli β * spinPauli α =
      Complex.I • ∑ γ : Fin 3, (leviCivita3 α β γ : ℂ) • spinPauli γ := by
  rw [spinPauli_def, spinPauli_def, (spinPauliVec_commutator _ _).2, spinPauliVec_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1
  have hcoord : ((EuclideanSpace.single α (1 : ℝ)).cross (EuclideanSpace.single β (1 : ℝ))) γ =
      leviCivita3 α β γ := by
    rw [leviCivita3_def, ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
      EuclideanSpace.tripleProd_cyclic, EuclideanSpace.tripleProd_def,
      EuclideanSpace.inner_single_left]
    simp
  rw [hcoord]

/-- Quantized deformation of the planar bracket (`L1048`):
`⟪e₃, a × b⟫ · I + ħ [a · σ, b · σ]`. -/
noncomputable def deformedBracket (hbar : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (⟪e3, a.cross b⟫ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (hbar : ℂ) • (spinPauliVec a * spinPauliVec b - spinPauliVec b * spinPauliVec a)

theorem deformedBracket_def (hbar : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    deformedBracket hbar a b =
      (⟪e3, a.cross b⟫ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (hbar : ℂ) • (spinPauliVec a * spinPauliVec b - spinPauliVec b * spinPauliVec a) := by rfl

/-- Classical limit `ħ = 0` recovers the scalar bracket `⟪e₃, a × b⟫ · I`. -/
theorem deformedBracket_zero (a b : EuclideanSpace ℝ (Fin 3)) :
    deformedBracket 0 a b = (⟪e3, a.cross b⟫ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [deformedBracket_def]

/-- Simplified form of `deformedBracket`: `⟪e₃, a × b⟫ · I + i ħ (a × b) · σ`. -/
theorem deformedBracket_eq (hbar : ℝ) (a b : EuclideanSpace ℝ (Fin 3)) :
    deformedBracket hbar a b =
      (⟪e3, a.cross b⟫ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        ((hbar : ℂ) * Complex.I) • spinPauliVec (a.cross b) := by
  rw [deformedBracket_def, (spinPauliVec_commutator a b).2, smul_smul]

/-- For the `σ₃`-eigenvectors `v₊ = ![1, 0]` and `v₋ = ![0, 1]`, the expectation values
`⟨v_±, σ_α v_±⟩` vanish for `α ≠ 2` and equal `±1/2` for `α = 2` (`L1058`). -/
theorem spinPauli_sigma3_eigenvector_expectation :
    let vPlus : Fin 2 → ℂ := ![1, 0]
    let vMinus : Fin 2 → ℂ := ![0, 1]
    (spinPauli 2 *ᵥ vPlus = (1 / 2 : ℂ) • vPlus) ∧
    (spinPauli 2 *ᵥ vMinus = -(1 / 2 : ℂ) • vMinus) ∧
    (∀ α : Fin 3, star vPlus ⬝ᵥ (spinPauli α *ᵥ vPlus) = if α = 2 then (1 / 2 : ℂ) else 0) ∧
    (∀ α : Fin 3, star vMinus ⬝ᵥ (spinPauli α *ᵥ vMinus) = if α = 2 then -(1 / 2 : ℂ) else 0) := by
  intro vPlus vMinus
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [spinPauli_def, spinPauliVec_def, TauCeti.pauli_apply, vPlus,
      mulVec, dotProduct, Fin.sum_univ_two]
  · ext i; fin_cases i <;> simp [spinPauli_def, spinPauliVec_def, TauCeti.pauli_apply, vMinus,
      mulVec, dotProduct, Fin.sum_univ_two]
  · intro α; fin_cases α <;> simp [spinPauli_def, spinPauliVec_def, TauCeti.pauli_apply, vPlus,
      mulVec, dotProduct, Fin.sum_univ_two]
  · intro α; fin_cases α <;> simp [spinPauli_def, spinPauliVec_def, TauCeti.pauli_apply, vMinus,
      mulVec, dotProduct, Fin.sum_univ_two]

/-- Semiclassical axial expectation formula (`L1060`): for `τ = (2 t₃) • e₃`, `a · τ = 2 a₃ t₃`. -/
theorem semiclassical_expectation_axial (a : EuclideanSpace ℝ (Fin 3)) (t3 : ℝ) :
    ⟪a, (2 * t3) • e3⟫ = 2 * a 2 * t3 := by
  rw [inner_smul_right, inner_e3_right]; ring

/-- Planar total pseudo-spin perturbation `J⁻ = ∑_j ⟨t_j^(1), t_j^(2), 0⟩` (`L1068`). -/
noncomputable def planarTotalPseudoSpin (N : ℕ) (t : SpinConfig N) : EuclideanSpace ℝ (Fin 3) :=
  ∑ j : Fin N, WithLp.toLp 2 ![t j 0, t j 1, 0]

theorem planarTotalPseudoSpin_def (N : ℕ) (t : SpinConfig N) :
    planarTotalPseudoSpin N t = ∑ j : Fin N, WithLp.toLp 2 ![t j 0, t j 1, 0] := by rfl

/-- First-order quantized perturbation Hamiltonian (`L1066`):
`Ĥ₁ = ∑_j 2 (ω_j - Ω) t_j^(3) - (λ / N) ‖J⁻‖²`. -/
noncomputable def richardsonGaudinH1 (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (t : SpinConfig N) : ℝ :=
  ∑ j : Fin N, 2 * (ω j - meanFreq N ω) * t j 2 - (lam / N) * ‖planarTotalPseudoSpin N t‖ ^ 2

theorem richardsonGaudinH1_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (t : SpinConfig N) :
    richardsonGaudinH1 N ω lam t =
      ∑ j : Fin N, 2 * (ω j - meanFreq N ω) * t j 2 -
        (lam / N) * ‖planarTotalPseudoSpin N t‖ ^ 2 := by rfl

/-- Semiclassical Anderson / Richardson–Gaudin pairing Hamiltonian with spectrum `ε` and pairing
coupling `g`: `∑_j 2 ε_j t_j^(3) - g ∑_{j,k} t_j⁺ t_k⁻` where `t_j^± = t_j^(1) ± i t_j^(2)`. -/
noncomputable def andersonPairingH1 (N : ℕ) (ε : Fin N → ℝ) (g : ℝ) (t : SpinConfig N) : ℂ :=
  ∑ j : Fin N, ((2 * ε j * t j 2 : ℝ) : ℂ) -
    (g : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
      ((t j 0 : ℂ) + Complex.I * (t j 1 : ℂ)) * ((t k 0 : ℂ) - Complex.I * (t k 1 : ℂ))

theorem andersonPairingH1_def (N : ℕ) (ε : Fin N → ℝ) (g : ℝ) (t : SpinConfig N) :
    andersonPairingH1 N ε g t =
      ∑ j : Fin N, ((2 * ε j * t j 2 : ℝ) : ℂ) -
        (g : ℂ) * ∑ j : Fin N, ∑ k : Fin N,
          ((t j 0 : ℂ) + Complex.I * (t j 1 : ℂ)) * ((t k 0 : ℂ) - Complex.I * (t k 1 : ℂ)) := by
  rfl

/-- Exact identification of `richardsonGaudinH1` with the semiclassical Richardson–Gaudin /
Anderson pairing Hamiltonian (`L1066`–`L1068`) with spectrum `ε_j = ω_j - Ω` and coupling
`g = λ / N`. -/
theorem richardsonGaudinH1_eq_andersonPairingH1 (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (t : SpinConfig N) :
    (richardsonGaudinH1 N ω lam t : ℂ) =
      andersonPairingH1 N (fun j ↦ ω j - meanFreq N ω) (lam / N) t := by
  have hnorm_sq : ‖planarTotalPseudoSpin N t‖ ^ 2 =
      (∑ j : Fin N, t j 0) ^ 2 + (∑ j : Fin N, t j 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hc0 : (planarTotalPseudoSpin N t) 0 = ∑ j : Fin N, t j 0 := by
      simp [planarTotalPseudoSpin_def]
    have hc1 : (planarTotalPseudoSpin N t) 1 = ∑ j : Fin N, t j 1 := by
      simp [planarTotalPseudoSpin_def]
    have hc2 : (planarTotalPseudoSpin N t) 2 = 0 := by
      simp [planarTotalPseudoSpin_def]
    rw [hc0, hc1, hc2]
    simp only [Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero]
  have hpair : ∑ j : Fin N, ∑ k : Fin N,
      ((t j 0 : ℂ) + Complex.I * (t j 1 : ℂ)) * ((t k 0 : ℂ) - Complex.I * (t k 1 : ℂ)) =
      (((∑ j : Fin N, t j 0) ^ 2 + (∑ j : Fin N, t j 1) ^ 2 : ℝ) : ℂ) := by
    have hfac : ∑ j : Fin N, ∑ k : Fin N,
        ((t j 0 : ℂ) + Complex.I * (t j 1 : ℂ)) * ((t k 0 : ℂ) - Complex.I * (t k 1 : ℂ)) =
        (∑ j : Fin N, ((t j 0 : ℂ) + Complex.I * (t j 1 : ℂ))) *
          (∑ k : Fin N, ((t k 0 : ℂ) - Complex.I * (t k 1 : ℂ))) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    rw [hfac, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    push_cast
    linear_combination -((∑ j : Fin N, (t j 1 : ℂ)) ^ 2) * Complex.I_sq
  rw [richardsonGaudinH1_def, andersonPairingH1_def, hnorm_sq, hpair]
  push_cast; rfl

/-- Connection between synchronized Kuramoto states (`solution`, `L508`) and the Richardson–Gaudin
single-particle spectrum `ε_j = ω_j - Ω`: on any planar unit configuration synchronized at mean
frequency `Ω`, `λ (J × S_j) = (ω_j - Ω) e₃`. -/
theorem sync_meanField_cross_eq_spectrum {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ} {θ : Fin N → ℝ}
    (hsync : ∀ j : Fin N, kuramotoRHS N ω lam θ j = meanFreq N ω) (j : Fin N) :
    lam • (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j)) =
      (ω j - meanFreq N ω) • e3 := by
  have hkur := kuramotoRHS_eq_sub_inner_e3_cross N ω lam θ j
  rw [hsync j] at hkur
  have hinner : lam * ⟪e3, (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j))⟫ =
      ω j - meanFreq N ω := by linarith
  have hJperp : ⟪e3, spinMeanField N (fun k ↦ planarSpin (θ k))⟫ = 0 := by
    rw [spinMeanField_def, inner_smul_right, inner_sum]; simp
  have hpar : (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j)) =
      ⟪e3, (spinMeanField N (fun k ↦ planarSpin (θ k))).cross (planarSpin (θ j))⟫ • e3 := by
    rw [← projE3_def, projE3_cross_eq_self hJperp (inner_e3_planarSpin (θ j))]
  nth_rw 1 [hpar]; rw [smul_smul, hinner]

/-- Azimuthal rotation by angle `φ` around the `e₃`-axis in `ℝ³`. -/
noncomputable def rotE3 (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2]

theorem rotE3_def (φ : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    rotE3 φ v = WithLp.toLp 2
      ![Real.cos φ * v 0 - Real.sin φ * v 1, Real.sin φ * v 0 + Real.cos φ * v 1, v 2] := by rfl

/-- Exact `U(1)` azimuthal rotation symmetry of the semiclassical Richardson–Gaudin Hamiltonian
`richardsonGaudinH1` around the `e₃`-axis. -/
theorem richardsonGaudinH1_rotE3_invariant (N : ℕ) (ω : Fin N → ℝ) (lam φ : ℝ)
    (t : SpinConfig N) :
    richardsonGaudinH1 N ω lam (fun j ↦ rotE3 φ (t j)) = richardsonGaudinH1 N ω lam t := by
  have hnorm_eq : ‖planarTotalPseudoSpin N (fun j ↦ rotE3 φ (t j))‖ ^ 2 =
      ‖planarTotalPseudoSpin N t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    have hc0 : (planarTotalPseudoSpin N (fun j ↦ rotE3 φ (t j))) 0 =
        Real.cos φ * (∑ j : Fin N, t j 0) - Real.sin φ * (∑ j : Fin N, t j 1) := by
      simp [planarTotalPseudoSpin_def, rotE3_def, Finset.sum_sub_distrib, Finset.mul_sum]
    have hc1 : (planarTotalPseudoSpin N (fun j ↦ rotE3 φ (t j))) 1 =
        Real.sin φ * (∑ j : Fin N, t j 0) + Real.cos φ * (∑ j : Fin N, t j 1) := by
      simp [planarTotalPseudoSpin_def, rotE3_def, Finset.sum_add_distrib, Finset.mul_sum]
    have hc2 : (planarTotalPseudoSpin N (fun j ↦ rotE3 φ (t j))) 2 = 0 := by
      simp [planarTotalPseudoSpin_def]
    have hd0 : (planarTotalPseudoSpin N t) 0 = ∑ j : Fin N, t j 0 := by
      simp [planarTotalPseudoSpin_def]
    have hd1 : (planarTotalPseudoSpin N t) 1 = ∑ j : Fin N, t j 1 := by
      simp [planarTotalPseudoSpin_def]
    have hd2 : (planarTotalPseudoSpin N t) 2 = 0 := by
      simp [planarTotalPseudoSpin_def]
    rw [hc0, hc1, hc2, hd0, hd1, hd2]
    simp only [Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero]
    linear_combination
      ((∑ j : Fin N, t j 0) ^ 2 + (∑ j : Fin N, t j 1) ^ 2) * Real.cos_sq_add_sin_sq φ
  rw [richardsonGaudinH1_def, richardsonGaudinH1_def, hnorm_eq]
  rfl

end PauliDeformationAndRichardsonGaudin

end Papers.arxiv_2601_00113
