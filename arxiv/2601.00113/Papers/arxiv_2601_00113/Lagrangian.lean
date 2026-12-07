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

public import Papers.arxiv_2601_00113.SpinModel
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lagrangian Formulation of the Generalized Spin Kuramoto Model

This module formalizes Section 3.2.1 (`Thm_Lagrangian`) of Kouchekian and Teodorescu
(`arXiv:2601.00113v2`), analyzing the spin Lagrangian on the configuration space `ℝ^{3N}`, its
exact Fréchet derivatives, smoothness, and Hamilton's principle of stationary action via
`TauCeti.lagrangianAction`, `TauCeti.IsActionStationary`, and
`TauCeti.isActionStationary_iff_eulerLagrange`.

## Main results

- `spinLagrangianGeneral`, `paperSpinLagrangian`, `spinLagrangian`: general frequency-signed spin
  Lagrangian, the paper's literal `-ω_j ‖S_j‖²` formula, and the sign-repaired `+ω_j ‖S_j‖²`
  formula whose Legendre transform matches the Section 3.2.2 Hamiltonian.
- `contDiff_spinLagrangianGeneral`, `hasFDerivAt_spinLagrangianGeneral_vel`,
  `hasFDerivAt_spinLagrangianGeneral_pos`: `C²` regularity and exact velocity and position Fréchet
  derivatives (retaining all mean-field cross-coupling terms).
- `isActionStationary_spinLagrangianGeneral_iff`, `isActionStationary_spinLagrangian_iff_spinRHS`,
  `isActionStationary_spinLagrangian_iff_spinRHS_unit`: exact Euler–Lagrange characterization and
  the repaired variational equivalence to the generalized spin Kuramoto equations on planar
  equal-norm (and planar unit) trajectories.
- `erratum_thm6_sign_counterexample`, `erratum_thm6_nonplanar_counterexample`,
  `erratum_thm6_unequal_norm_counterexample`, `erratum_thm6_skew_quadratic_fderiv_zero`: formal
  counterexamples documenting the discrepancies in the literal statement and proof of
  `Thm_Lagrangian`.
- `nonvacuity_rotating_two_spin_stationary`: explicit rotating non-trivial two-oscillator planar
  unit-spin Kuramoto solution with distinct frequencies and nonzero coupling that is stationary for
  `spinLagrangian`.

## Formalization Notes

1. In `Thm_Lagrangian`, the frequency term `-ω_j ‖S_j‖²` produces the opposite-sign frequency
   `-ω_j (e₃ × S_j)` in the Euler–Lagrange equation on planar equal-norm spins; replacing it with
   `+ω_j ‖S_j‖²` restores the spin Kuramoto equation and agrees with the Legendre transform to the
   Hamiltonian of Section 3.2.2.
2. Stationarity for either frequency sign fails on non-planar spin solutions (`⟪e₃, S_j⟫ ≠ 0`) and
   on planar unequal-norm spin solutions (where the `(λ/N) ∑_k (‖S_k‖² - ‖S_j‖²) (e₃ × S_k)`
   variation of the mean field does not vanish).
3. In the concluding remark of the proof of `Thm_Lagrangian`, the skew quadratic form
   `S_j ↦ ⟪S_j, e₃ × S_j⟫` is identically zero and therefore has Fréchet derivative `0`, not
   `2 e₃ × S_j`.
-/

@[expose] public section

namespace Papers.arxiv_2601_00113

open Finset Filter Set
open scoped RealInnerProductSpace Topology

/-- Configuration space `ℝ^{3N}` for `N` spin vectors in `ℝ³`. -/
abbrev SpinConfig (N : ℕ) := Fin N → EuclideanSpace ℝ (Fin 3)

section ProjectorAndTerms

private theorem cross_zero_right (u : EuclideanSpace ℝ (Fin 3)) :
    u.cross (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
  ext i; rw [EuclideanSpace.cross_def]; fin_cases i <;> simp [crossProduct]

private theorem sum_cross_e3_right {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3)) :
    e3.cross (∑ k ∈ s, f k) = ∑ k ∈ s, e3.cross (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cross_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EuclideanSpace.cross_add_right, ih]

/-- Orthogonal projector `v ↦ ⟪e₃, v⟫ • e₃` onto the `e₃`-axis. -/
noncomputable def projE3 (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ⟪e3, v⟫ • e3

/-- Definitional formula for `projE3`. -/
theorem projE3_def (v : EuclideanSpace ℝ (Fin 3)) : projE3 v = ⟪e3, v⟫ • e3 := rfl

/-- `projE3` vanishes on vectors orthogonal to `e₃`. -/
theorem projE3_eq_zero_of_perp {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪e3, v⟫ = 0) :
    projE3 v = 0 := by
  rw [projE3_def, hv, zero_smul]

/-- `projE3` is idempotent. -/
theorem projE3_idem (v : EuclideanSpace ℝ (Fin 3)) : projE3 (projE3 v) = projE3 v := by
  rw [projE3_def, projE3_def, inner_smul_right, real_inner_self_eq_norm_sq, norm_e3, one_pow,
    mul_one]

/-- Double cross product identity `e₃ × (e₃ × v) = projE3 v - v`. -/
theorem e3_cross_e3_cross (v : EuclideanSpace ℝ (Fin 3)) :
    e3.cross (e3.cross v) = projE3 v - v := by
  rw [EuclideanSpace.cross_cross_right, real_inner_self_eq_norm_sq, norm_e3, one_pow, one_smul,
    projE3_def]

/-- For vectors orthogonal to `e₃`, their cross product is invariant under `projE3`. -/
theorem projE3_cross_eq_self {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ⟪e3, u⟫ = 0) (hv : ⟪e3, v⟫ = 0) : projE3 (u.cross v) = u.cross v := by
  rw [cross_eq_inner_cross_e3_smul hu hv, projE3_def, inner_smul_right, real_inner_self_eq_norm_sq,
    norm_e3, one_pow, mul_one]

/-- A vector in `ℝ³` vanishes iff both `e₃ × v` and `⟪e₃, v⟫` vanish. -/
theorem vec_eq_zero_iff_e3_cross_and_inner (v : EuclideanSpace ℝ (Fin 3)) :
    v = 0 ↔ e3.cross v = 0 ∧ ⟪e3, v⟫ = 0 := by
  refine ⟨fun hv ↦ by simp [hv, cross_zero_right], fun ⟨hc, hi⟩ ↦ ?_⟩
  have h := e3_cross_e3_cross v
  rw [hc, cross_zero_right, projE3_eq_zero_of_perp hi, zero_sub] at h
  exact neg_eq_zero.mp h.symm

/-- Cyclic triple-product identity `⟪e₃ × u, v⟫ = ⟪e₃, u × v⟫`. -/
theorem inner_e3_cross_eq_inner_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪e3.cross u, v⟫ = ⟪e3, u.cross v⟫ := by
  rw [real_inner_comm, ← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
    EuclideanSpace.tripleProd_def]

/-- Skew-symmetry of the bilinear form `(u, v) ↦ ⟪e₃ × u, v⟫`. -/
theorem inner_e3_cross_skew (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪e3.cross u, v⟫ = -⟪e3.cross v, u⟫ := by
  rw [inner_e3_cross_eq_inner_cross, inner_e3_cross_eq_inner_cross,
    EuclideanSpace.cross_anticomm v u, inner_neg_right]

/-- Kinetic-type term `⟪e₃, v × S⟫` of the spin Lagrangian. -/
noncomputable def lagrangianTerm1 (S v : EuclideanSpace ℝ (Fin 3)) : ℝ := ⟪e3, v.cross S⟫

/-- Definitional formula for `lagrangianTerm1`. -/
theorem lagrangianTerm1_def (S v : EuclideanSpace ℝ (Fin 3)) :
    lagrangianTerm1 S v = ⟪e3, v.cross S⟫ := rfl

/-- Natural-frequency term `freqSign * ω * ‖S‖²` of the spin Lagrangian. -/
noncomputable def lagrangianTerm2 (freqSign ω : ℝ) (S : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  freqSign * ω * ‖S‖ ^ 2

/-- Definitional formula for `lagrangianTerm2`. -/
theorem lagrangianTerm2_def (freqSign ω : ℝ) (S : EuclideanSpace ℝ (Fin 3)) :
    lagrangianTerm2 freqSign ω S = freqSign * ω * ‖S‖ ^ 2 := rfl

/-- Mean-field interaction term `λ ⟪e₃ × ((J × S_j) × S_j), S_j⟫` of the spin Lagrangian. -/
noncomputable def lagrangianTerm3 (N : ℕ) (lam : ℝ) (S : SpinConfig N) (j : Fin N) : ℝ :=
  lam * ⟪e3.cross (((spinMeanField N S).cross (S j)).cross (S j)), S j⟫

/-- Definitional formula for `lagrangianTerm3`. -/
theorem lagrangianTerm3_def (N : ℕ) (lam : ℝ) (S : SpinConfig N) (j : Fin N) :
    lagrangianTerm3 N lam S j =
      lam * ⟪e3.cross (((spinMeanField N S).cross (S j)).cross (S j)), S j⟫ := rfl

/-- Expressing `lagrangianTerm1` in terms of the canonical momentum `spinDual S = S × e₃`. -/
theorem lagrangianTerm1_eq_inner_spinDual (S v : EuclideanSpace ℝ (Fin 3)) :
    lagrangianTerm1 S v = ⟪spinDual S, v⟫ := by
  rw [lagrangianTerm1_def, ← inner_e3_cross_eq_inner_cross, inner_e3_cross_skew, spinDual_def,
    EuclideanSpace.cross_anticomm S e3, inner_neg_left, neg_neg]

/-- Expressing `lagrangianTerm1` as `⟪e₃ × v, S⟫`. -/
theorem lagrangianTerm1_eq_inner_e3_cross (S v : EuclideanSpace ℝ (Fin 3)) :
    lagrangianTerm1 S v = ⟪e3.cross v, S⟫ := by
  rw [lagrangianTerm1_def, inner_e3_cross_eq_inner_cross]

/-- Simplification of the triple-cross interaction term `lagrangianTerm3` via BAC–CAB. -/
theorem lagrangianTerm3_eq (N : ℕ) (lam : ℝ) (S : SpinConfig N) (j : Fin N) :
    lagrangianTerm3 N lam S j =
      -lam * ‖S j‖ ^ 2 * ⟪e3, (spinMeanField N S).cross (S j)⟫ := by
  rw [lagrangianTerm3_def, EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq,
    sub_eq_add_neg, EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
    ← neg_smul, EuclideanSpace.cross_smul_right, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_comm (S j) (e3.cross (S j)),
    EuclideanSpace.inner_cross_self e3 (S j), mul_zero, zero_add,
    inner_e3_cross_eq_inner_cross]
  ring

/-- Self-term subtraction form of `lagrangianTerm3` isolating the `S_j`-independent mean field. -/
theorem lagrangianTerm3_eq_sub_self (N : ℕ) (lam : ℝ) (S : SpinConfig N) (j : Fin N) :
    lagrangianTerm3 N lam S j =
      -lam * ‖S j‖ ^ 2 * ⟪e3.cross (spinMeanField N S - (N : ℝ)⁻¹ • S j), S j⟫ := by
  rw [lagrangianTerm3_eq, ← inner_e3_cross_eq_inner_cross, sub_eq_add_neg,
    EuclideanSpace.cross_add_right, ← neg_smul, EuclideanSpace.cross_smul_right, inner_add_left,
    real_inner_smul_left, real_inner_comm (S j) (e3.cross (S j)),
    EuclideanSpace.inner_cross_self e3 (S j), mul_zero, add_zero]

/-- Parameterized spin Lagrangian with frequency sign `freqSign`. -/
noncomputable def spinLagrangianGeneral (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (x : SpinConfig N × SpinConfig N) : ℝ :=
  ∑ j : Fin N, (lagrangianTerm1 (x.1 j) (x.2 j) +
    lagrangianTerm2 freqSign (ω j) (x.1 j) + lagrangianTerm3 N lam x.1 j)

/-- Expanded definitional formula for `spinLagrangianGeneral`. -/
theorem spinLagrangianGeneral_def (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (x : SpinConfig N × SpinConfig N) :
    spinLagrangianGeneral N ω lam freqSign x =
      ∑ j : Fin N, (⟪e3, (x.2 j).cross (x.1 j)⟫ + freqSign * ω j * ‖x.1 j‖ ^ 2 +
        lam * ⟪e3.cross (((spinMeanField N x.1).cross (x.1 j)).cross (x.1 j)), x.1 j⟫) := rfl

/-- The literal spin Lagrangian stated in the paper (`freqSign = -1`). -/
noncomputable def paperSpinLagrangian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (x : SpinConfig N × SpinConfig N) : ℝ :=
  spinLagrangianGeneral N ω lam (-1) x

/-- Definitional formula for `paperSpinLagrangian`. -/
theorem paperSpinLagrangian_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (x : SpinConfig N × SpinConfig N) :
    paperSpinLagrangian N ω lam x = spinLagrangianGeneral N ω lam (-1) x := rfl

/-- The sign-repaired spin Lagrangian (`freqSign = 1`), yielding the generalized spin Kuramoto
equations on planar equal-norm trajectories and matching the Section 3.2.2 Legendre transform. -/
noncomputable def spinLagrangian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (x : SpinConfig N × SpinConfig N) : ℝ :=
  spinLagrangianGeneral N ω lam 1 x

/-- Definitional formula for `spinLagrangian`. -/
theorem spinLagrangian_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (x : SpinConfig N × SpinConfig N) :
    spinLagrangian N ω lam x = spinLagrangianGeneral N ω lam 1 x := rfl

/-- Exact Legendre transform of `spinLagrangian` with respect to the canonical momentum
`P_j = spinDual (S j)`. -/
theorem legendre_spinLagrangian_eq (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (S v : SpinConfig N) :
    (∑ j : Fin N, ⟪spinDual (S j), v j⟫) - spinLagrangian N ω lam (S, v) =
      ∑ j : Fin N, (-ω j * ‖S j‖ ^ 2 +
        lam * ‖S j‖ ^ 2 * ⟪e3, (spinMeanField N S).cross (S j)⟫) := by
  rw [spinLagrangian_def, spinLagrangianGeneral, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangianTerm1_eq_inner_spinDual, lagrangianTerm2_def, lagrangianTerm3_eq]; ring

/-- Sum of the naive single-variable residual vectors across all spins. -/
theorem sum_cross_meanField_sub_self (N : ℕ) (lam : ℝ) (S : SpinConfig N) :
    ∑ j : Fin N, (-lam) • e3.cross (spinMeanField N S - (N : ℝ)⁻¹ • S j) =
      -(lam * ((N : ℝ) - 1)) • e3.cross (spinMeanField N S) := by
  calc ∑ j : Fin N, (-lam) • e3.cross (spinMeanField N S - (N : ℝ)⁻¹ • S j)
      = (-lam) • ∑ j : Fin N, (e3.cross (spinMeanField N S) - (N : ℝ)⁻¹ • e3.cross (S j)) := by
        rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sub_eq_add_neg, EuclideanSpace.cross_add_right, ← neg_smul,
          EuclideanSpace.cross_smul_right]; module
    _ = (-lam) • ((N : ℝ) • e3.cross (spinMeanField N S) -
          (N : ℝ)⁻¹ • ∑ j : Fin N, e3.cross (S j)) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Nat.cast_smul_eq_nsmul, Finset.smul_sum]
    _ = (-lam) • ((N : ℝ) • e3.cross (spinMeanField N S) - e3.cross (spinMeanField N S)) := by
        rw [← sum_cross_e3_right, show (N : ℝ)⁻¹ • e3.cross (∑ j : Fin N, S j) =
          e3.cross (spinMeanField N S) by rw [spinMeanField_def, EuclideanSpace.cross_smul_right]]
    _ = -(lam * ((N : ℝ) - 1)) • e3.cross (spinMeanField N S) := by module

end ProjectorAndTerms

section FrechetDerivatives

private noncomputable def crossE3CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun v ↦ e3.cross v
     map_add' := fun u v ↦ EuclideanSpace.cross_add_right e3 u v
     map_smul' := fun c v ↦ EuclideanSpace.cross_smul_right c e3 v } :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).toContinuousLinearMap

private theorem crossE3CLM_apply (v : EuclideanSpace ℝ (Fin 3)) : crossE3CLM v = e3.cross v := rfl

private noncomputable def spinDualCLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  -crossE3CLM

private theorem spinDualCLM_apply (v : EuclideanSpace ℝ (Fin 3)) : spinDualCLM v = spinDual v := by
  change -(e3.cross v) = v.cross e3
  rw [EuclideanSpace.cross_anticomm v e3, neg_neg]

private noncomputable def spinMeanFieldCLM (N : ℕ) :
    SpinConfig N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (N : ℝ)⁻¹ • ∑ k : Fin N,
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k

private theorem spinMeanFieldCLM_apply (N : ℕ) (S : SpinConfig N) :
    spinMeanFieldCLM N S = spinMeanField N S := by
  simp [spinMeanFieldCLM, spinMeanField_def]

/-- Continuous linear functional `δ ↦ ∑_j ⟪w j, δ j⟫` representing a covector on `SpinConfig N`. -/
noncomputable def spinInnerSumCLM (N : ℕ) (w : SpinConfig N) : SpinConfig N →L[ℝ] ℝ :=
  ∑ j : Fin N, (innerSL ℝ (w j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j)

/-- Evaluation formula for `spinInnerSumCLM`. -/
@[simp] theorem spinInnerSumCLM_apply (N : ℕ) (w δ : SpinConfig N) :
    spinInnerSumCLM N w δ = ∑ j : Fin N, ⟪w j, δ j⟫ := by
  simp [spinInnerSumCLM]

/-- `spinInnerSumCLM N` is injective on `SpinConfig N`. -/
theorem spinInnerSumCLM_injective (N : ℕ) : Function.Injective (spinInnerSumCLM N) := by
  intro w₁ w₂ h
  funext j
  have heq := DFunLike.congr_fun h
    (Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j (w₁ j - w₂ j))
  simp only [spinInnerSumCLM_apply] at heq
  have hsingle : ∀ w : SpinConfig N,
      ∑ k : Fin N, ⟪w k, Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))
        j (w₁ j - w₂ j) k⟫ = ⟪w j, w₁ j - w₂ j⟫ := fun w ↦ by
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [Pi.single_eq_of_ne hkj])
      (fun hmem ↦ absurd (Finset.mem_univ j) hmem), Pi.single_eq_same]
  rw [hsingle w₁, hsingle w₂] at heq
  have hnorm : ‖w₁ j - w₂ j‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left]; linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

private noncomputable def spinMomentumCLM (N : ℕ) :
    SpinConfig N →L[ℝ] (SpinConfig N →L[ℝ] ℝ) :=
  ({ toFun := fun S ↦ spinInnerSumCLM N (fun j ↦ spinDual (S j))
     map_add' := fun S₁ S₂ ↦ by
       ext δ; simp only [spinInnerSumCLM_apply, add_apply, Pi.add_apply, spinDual_def,
         EuclideanSpace.cross_add_left, inner_add_left, Finset.sum_add_distrib]
     map_smul' := fun c S ↦ by
       ext δ; simp only [spinInnerSumCLM_apply, smul_apply, Pi.smul_apply, RingHom.id_apply,
         smul_eq_mul, spinDual_def, EuclideanSpace.cross_smul_left, real_inner_smul_left,
         Finset.mul_sum] } :
    SpinConfig N →ₗ[ℝ] (SpinConfig N →L[ℝ] ℝ)).toContinuousLinearMap

private theorem spinMomentumCLM_apply (N : ℕ) (S : SpinConfig N) :
    spinMomentumCLM N S = spinInnerSumCLM N (fun j ↦ spinDual (S j)) := rfl

private theorem spinLagrangianGeneral_eq_inner_form (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (x : SpinConfig N × SpinConfig N) :
    spinLagrangianGeneral N ω lam freqSign x =
      ∑ j : Fin N, (⟪spinDualCLM (x.1 j), x.2 j⟫ + freqSign * ω j * ⟪x.1 j, x.1 j⟫ +
        (-lam) * ⟪x.1 j, x.1 j⟫ * ⟪crossE3CLM (spinMeanFieldCLM N x.1), x.1 j⟫) := by
  rw [spinLagrangianGeneral]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lagrangianTerm1_eq_inner_spinDual, lagrangianTerm2_def, lagrangianTerm3_eq,
    spinDualCLM_apply, crossE3CLM_apply, spinMeanFieldCLM_apply,
    inner_e3_cross_eq_inner_cross, real_inner_self_eq_norm_sq]

/-- Smoothness (`C²`) of `spinLagrangianGeneral` on `ℝ × (ℝ^{3N} × ℝ^{3N})`. -/
theorem contDiff_spinLagrangianGeneral (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (fun _ : ℝ ↦ spinLagrangianGeneral N ω lam freqSign)) := by
  have hfun : Function.uncurry (fun _ : ℝ ↦ spinLagrangianGeneral N ω lam freqSign) =
      fun p : ℝ × (SpinConfig N × SpinConfig N) ↦
        ∑ j : Fin N, (⟪spinDualCLM (p.2.1 j), p.2.2 j⟫ +
          freqSign * ω j * ⟪p.2.1 j, p.2.1 j⟫ +
          (-lam) * ⟪p.2.1 j, p.2.1 j⟫ * ⟪crossE3CLM (spinMeanFieldCLM N p.2.1), p.2.1 j⟫) :=
    funext fun p ↦ spinLagrangianGeneral_eq_inner_form N ω lam freqSign p.2
  rw [hfun]
  have hS : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hv : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  refine ContDiff.sum fun j _ ↦ ?_
  have hSj : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦ p.2.1 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))
      j).contDiff.comp hS
  have hvj : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦ p.2.2 j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))
      j).contDiff.comp hv
  have h1 : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦
      ⟪spinDualCLM (p.2.1 j), p.2.2 j⟫) :=
    (spinDualCLM.contDiff.comp hSj).inner ℝ hvj
  have hsq : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦ ⟪p.2.1 j, p.2.1 j⟫) :=
    hSj.inner ℝ hSj
  have h2 : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦
      freqSign * ω j * ⟪p.2.1 j, p.2.1 j⟫) :=
    contDiff_const.mul hsq
  have hmean : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦
      crossE3CLM (spinMeanFieldCLM N p.2.1)) :=
    (crossE3CLM.comp (spinMeanFieldCLM N)).contDiff.comp hS
  have h3 : ContDiff ℝ 2 (fun p : ℝ × (SpinConfig N × SpinConfig N) ↦
      (-lam) * ⟪p.2.1 j, p.2.1 j⟫ * ⟪crossE3CLM (spinMeanFieldCLM N p.2.1), p.2.1 j⟫) :=
    (contDiff_const.mul hsq).mul (hmean.inner ℝ hSj)
  exact (h1.add h2).add h3

/-- Exact velocity Fréchet derivative of `spinLagrangianGeneral`: `∂L/∂Ṡ_j = spinDual S_j`. -/
theorem hasFDerivAt_spinLagrangianGeneral_vel (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v : SpinConfig N) :
    HasFDerivAt (fun u ↦ spinLagrangianGeneral N ω lam freqSign (S, u))
      (spinInnerSumCLM N (fun j ↦ spinDual (S j))) v := by
  let c : ℝ := ∑ j : Fin N, (lagrangianTerm2 freqSign (ω j) (S j) + lagrangianTerm3 N lam S j)
  have hfun : (fun u ↦ spinLagrangianGeneral N ω lam freqSign (S, u)) =
      fun u ↦ spinInnerSumCLM N (fun j ↦ spinDual (S j)) u + c := by
    funext u
    rw [spinLagrangianGeneral, spinInnerSumCLM_apply]
    simp only [c, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [lagrangianTerm1_eq_inner_spinDual]; ring
  rw [hfun]
  exact (spinInnerSumCLM N (fun j ↦ spinDual (S j))).hasFDerivAt.add_const c

/-- Evaluated velocity Fréchet derivative of `spinLagrangianGeneral`. -/
theorem fderiv_spinLagrangianGeneral_vel_apply (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v δv : SpinConfig N) :
    fderiv ℝ (fun u ↦ spinLagrangianGeneral N ω lam freqSign (S, u)) v δv =
      ∑ j : Fin N, ⟪spinDual (S j), δv j⟫ := by
  rw [(hasFDerivAt_spinLagrangianGeneral_vel N ω lam freqSign S v).fderiv, spinInnerSumCLM_apply]

/-- Exact position gradient `∂L / ∂S_j` of `spinLagrangianGeneral`, including all mean-field
cross-coupling variations across spins. -/
noncomputable def spinLagrangianGradPos (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v : SpinConfig N) (j : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  e3.cross (v j) + (2 * freqSign * ω j) • S j -
    (2 * lam * ⟪e3, (spinMeanField N S).cross (S j)⟫) • S j +
    (lam / N) • ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k)

/-- Definitional formula for `spinLagrangianGradPos`. -/
theorem spinLagrangianGradPos_def (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v : SpinConfig N) (j : Fin N) :
    spinLagrangianGradPos N ω lam freqSign S v j =
      e3.cross (v j) + (2 * freqSign * ω j) • S j -
        (2 * lam * ⟪e3, (spinMeanField N S).cross (S j)⟫) • S j +
        (lam / N) • ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k) := rfl

/-- Exact position Fréchet derivative of `spinLagrangianGeneral` in `ℝ^{3N}`. -/
theorem hasFDerivAt_spinLagrangianGeneral_pos (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v : SpinConfig N) :
    HasFDerivAt (fun y ↦ spinLagrangianGeneral N ω lam freqSign (y, v))
      (spinInnerSumCLM N (spinLagrangianGradPos N ω lam freqSign S v)) S := by
  have hfun : (fun y ↦ spinLagrangianGeneral N ω lam freqSign (y, v)) =
      fun y ↦ ∑ j : Fin N, (⟪e3.cross (v j), y j⟫ + freqSign * ω j * ⟪y j, y j⟫ +
        (-lam) * ⟪y j, y j⟫ * ⟪crossE3CLM (spinMeanFieldCLM N y), y j⟫) := by
    funext y
    rw [spinLagrangianGeneral]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [lagrangianTerm1_eq_inner_e3_cross, lagrangianTerm2_def, lagrangianTerm3_eq,
      crossE3CLM_apply, spinMeanFieldCLM_apply,
      inner_e3_cross_eq_inner_cross (spinMeanField N y) (y j), real_inner_self_eq_norm_sq]
  rw [hfun]
  have hproj : ∀ j : Fin N, HasFDerivAt (fun y : SpinConfig N ↦ y j)
      (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j) S :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).hasFDerivAt
  have hmean : HasFDerivAt (fun y : SpinConfig N ↦ crossE3CLM (spinMeanFieldCLM N y))
      (crossE3CLM.comp (spinMeanFieldCLM N)) S :=
    (crossE3CLM.comp (spinMeanFieldCLM N)).hasFDerivAt
  have hterm : ∀ j : Fin N, HasFDerivAt
      (fun y : SpinConfig N ↦ ⟪e3.cross (v j), y j⟫ + freqSign * ω j * ⟪y j, y j⟫ +
        (-lam) * ⟪y j, y j⟫ * ⟪crossE3CLM (spinMeanFieldCLM N y), y j⟫) _ S := fun j ↦ by
    have h1 := (hasFDerivAt_const (e3.cross (v j)) S).inner ℝ (hproj j)
    have hsq := (hproj j).inner ℝ (hproj j)
    have h2 := hsq.const_mul (freqSign * ω j)
    have h3 := (hsq.const_mul (-lam)).mul (hmean.inner ℝ (hproj j))
    exact (h1.add h2).add h3
  refine (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hterm j).congr_fderiv ?_
  ext δS
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.proj_apply,
    zero_apply, spinInnerSumCLM_apply, crossE3CLM_apply, spinMeanFieldCLM_apply, smul_eq_mul,
    inner_zero_left, add_zero]
  have hswap : ∑ j : Fin N, (-lam * ⟪S j, S j⟫) * ⟪e3.cross (spinMeanField N δS), S j⟫ =
      ∑ j : Fin N, (lam / N) * ∑ k : Fin N, ‖S k‖ ^ 2 * ⟪e3.cross (S k), δS j⟫ := by
    calc ∑ j : Fin N, (-lam * ⟪S j, S j⟫) * ⟪e3.cross (spinMeanField N δS), S j⟫
        = ∑ k : Fin N, lam * ‖S k‖ ^ 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ⟪e3.cross (S k), δS j⟫) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_self_eq_norm_sq, inner_e3_cross_skew (spinMeanField N δS) (S k),
            spinMeanField_def, inner_smul_right, inner_sum]; ring
      _ = ∑ k : Fin N, ∑ j : Fin N, (lam / N) * (‖S k‖ ^ 2 * ⟪e3.cross (S k), δS j⟫) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [div_eq_mul_inv]; ring
      _ = ∑ j : Fin N, ∑ k : Fin N, (lam / N) * (‖S k‖ ^ 2 * ⟪e3.cross (S k), δS j⟫) :=
          Finset.sum_comm
      _ = ∑ j : Fin N, (lam / N) * ∑ k : Fin N, ‖S k‖ ^ 2 * ⟪e3.cross (S k), δS j⟫ :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiag : ∀ j : Fin N,
      (-lam * ⟪S j, S j⟫) * ⟪e3.cross (spinMeanField N S), δS j⟫ =
        -(lam / N) * ∑ k : Fin N, ‖S j‖ ^ 2 * ⟪e3.cross (S k), δS j⟫ := fun j ↦ by
    rw [real_inner_self_eq_norm_sq, spinMeanField_def, EuclideanSpace.cross_smul_right,
      sum_cross_e3_right, real_inner_smul_left, sum_inner, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [div_eq_mul_inv]; ring
  have hsplit : ∑ j : Fin N,
      (⟪e3.cross (v j), δS j⟫ + freqSign * ω j * (⟪S j, δS j⟫ + ⟪δS j, S j⟫) +
        ((-lam * ⟪S j, S j⟫) * (⟪e3.cross (spinMeanField N S), δS j⟫ +
            ⟪e3.cross (spinMeanField N δS), S j⟫) +
          ⟪e3.cross (spinMeanField N S), S j⟫ * (-lam * (⟪S j, δS j⟫ + ⟪δS j, S j⟫)))) =
      (∑ j : Fin N, (⟪e3.cross (v j), δS j⟫ +
          freqSign * ω j * (⟪S j, δS j⟫ + ⟪δS j, S j⟫) +
          ⟪e3.cross (spinMeanField N S), S j⟫ * (-lam * (⟪S j, δS j⟫ + ⟪δS j, S j⟫)) +
          (-lam * ⟪S j, S j⟫) * ⟪e3.cross (spinMeanField N S), δS j⟫)) +
        ∑ j : Fin N, (-lam * ⟪S j, S j⟫) * ⟪e3.cross (spinMeanField N δS), S j⟫ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hdiag j, spinLagrangianGradPos_def, inner_add_left, inner_sub_left, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, sum_inner]
  have hsum_diff : ∑ k : Fin N, ⟪(‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k), δS j⟫ =
      (∑ k : Fin N, ‖S k‖ ^ 2 * ⟪e3.cross (S k), δS j⟫) -
        ∑ k : Fin N, ‖S j‖ ^ 2 * ⟪e3.cross (S k), δS j⟫ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, sub_mul]
  rw [hsum_diff, inner_e3_cross_eq_inner_cross (spinMeanField N S) (S j),
    real_inner_comm (δS j) (S j)]
  ring

/-- Evaluated position Fréchet derivative of `spinLagrangianGeneral`. -/
theorem fderiv_spinLagrangianGeneral_pos_apply (N : ℕ) (ω : Fin N → ℝ) (lam freqSign : ℝ)
    (S v δS : SpinConfig N) :
    fderiv ℝ (fun y ↦ spinLagrangianGeneral N ω lam freqSign (y, v)) S δS =
      ∑ j : Fin N, ⟪spinLagrangianGradPos N ω lam freqSign S v j, δS j⟫ := by
  rw [(hasFDerivAt_spinLagrangianGeneral_pos N ω lam freqSign S v).fderiv, spinInnerSumCLM_apply]

end FrechetDerivatives

section EulerLagrange

/-- Exact Euler–Lagrange equations for `spinLagrangianGeneral` on `ℝ^{3N}` via
`TauCeti.isActionStationary_iff_eulerLagrange`. -/
theorem isActionStationary_spinLagrangianGeneral_iff {N : ℕ} {ω : Fin N → ℝ}
    {lam freqSign T : ℝ} {S : ℝ → SpinConfig N}
    (hS : ∀ t ∈ uIcc 0 T, ContDiffAt ℝ 2 S t) :
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangianGeneral N ω lam freqSign x) S 0 T ↔
      ∀ t ∈ uIoo 0 T, ∀ j : Fin N,
        -(2 : ℝ) • e3.cross (deriv (fun r ↦ S r j) t) - (2 * freqSign * ω j) • S t j +
          (2 * lam * ⟪e3, (spinMeanField N (S t)).cross (S t j)⟫) • S t j -
          (lam / N) • ∑ k : Fin N, (‖S t k‖ ^ 2 - ‖S t j‖ ^ 2) • e3.cross (S t k) = 0 := by
  have hL : ∀ t ∈ uIcc 0 T,
      ContDiffAt ℝ 2 (Function.uncurry (fun _ : ℝ ↦ spinLagrangianGeneral N ω lam freqSign))
        (t, (S t, deriv S t)) :=
    fun _ _ ↦ (contDiff_spinLagrangianGeneral N ω lam freqSign).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hS hL]
  refine forall₂_congr fun t ht ↦ ?_
  have hSdiff : DifferentiableAt ℝ S t := (hS t (uIoo_subset_uIcc_self ht)).differentiableAt
    (by norm_num)
  have hSderiv : HasDerivAt S (deriv S t) t := hSdiff.hasDerivAt
  have hcoord : ∀ j : Fin N, deriv (fun r ↦ S r j) t = deriv S t j := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).hasFDerivAt.comp_hasDerivAt t
      hSderiv).deriv
  have hmom_fun : (fun s ↦ fderiv ℝ (fun u ↦ spinLagrangianGeneral N ω lam freqSign (S s, u))
      (deriv S s)) = fun s ↦ spinMomentumCLM N (S s) := funext fun s ↦ by
    rw [(hasFDerivAt_spinLagrangianGeneral_vel N ω lam freqSign (S s) (deriv S s)).fderiv,
      spinMomentumCLM_apply]
  have hmom_deriv : HasDerivAt (fun s ↦ spinMomentumCLM N (S s))
      (spinMomentumCLM N (deriv S t)) t :=
    (spinMomentumCLM N).hasFDerivAt.comp_hasDerivAt t hSderiv
  rw [hmom_fun, (hasFDerivAt_spinLagrangianGeneral_pos N ω lam freqSign (S t) (deriv S t)).fderiv]
  constructor
  · intro hEL j
    have heq : spinInnerSumCLM N (fun k ↦ spinDual (deriv S t k)) =
        spinInnerSumCLM N (spinLagrangianGradPos N ω lam freqSign (S t) (deriv S t)) :=
      hmom_deriv.unique hEL
    have hj := congr_fun (spinInnerSumCLM_injective N heq) j
    rw [hcoord j]
    have hsub : spinDual (deriv S t j) -
        spinLagrangianGradPos N ω lam freqSign (S t) (deriv S t) j = 0 := sub_eq_zero.mpr hj
    rw [spinDual_def, EuclideanSpace.cross_anticomm e3 (deriv S t j),
      spinLagrangianGradPos_def] at hsub
    rw [← hsub]; module
  · intro hres
    have heq : spinMomentumCLM N (deriv S t) =
        spinInnerSumCLM N (spinLagrangianGradPos N ω lam freqSign (S t) (deriv S t)) := by
      rw [spinMomentumCLM_apply]
      congr 1; funext j
      have hj := hres j
      rw [hcoord j] at hj
      rw [spinDual_def, EuclideanSpace.cross_anticomm e3 (deriv S t j),
        spinLagrangianGradPos_def, ← sub_eq_zero, ← hj]
      module
    rwa [← heq]

/-- Left cross product with `e₃` on the equal-norm Euler–Lagrange residual recovers the projected
spin equation. -/
theorem e3_cross_spinELResidual_eq {N : ℕ} {ω : Fin N → ℝ} {lam freqSign : ℝ}
    {S v : SpinConfig N} {j : Fin N} (heqnorm : ∀ k : Fin N, ‖S k‖ = ‖S j‖) :
    e3.cross (-(2 : ℝ) • e3.cross (v j) - (2 * freqSign * ω j) • S j +
        (2 * lam * ⟪e3, (spinMeanField N S).cross (S j)⟫) • S j -
        (lam / N) • ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k)) =
      (2 : ℝ) • ((v j - projE3 (v j)) - (freqSign * ω j) • e3.cross (S j) -
        lam • (S j).cross (projE3 ((spinMeanField N S).cross (S j)))) := by
  have hsum0 : ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [heqnorm k, sub_self, zero_smul]
  have hcross_sub : ∀ a b : EuclideanSpace ℝ (Fin 3),
      e3.cross (a - b) = e3.cross a - e3.cross b := fun a b ↦ by
    rw [sub_eq_add_neg, EuclideanSpace.cross_add_right, ← neg_one_smul ℝ b,
      EuclideanSpace.cross_smul_right, neg_one_smul, ← sub_eq_add_neg]
  have hproj_term : (S j).cross (projE3 ((spinMeanField N S).cross (S j))) =
      (-⟪e3, (spinMeanField N S).cross (S j)⟫) • e3.cross (S j) := by
    rw [projE3_def, EuclideanSpace.cross_smul_right, EuclideanSpace.cross_anticomm e3 (S j),
      smul_neg, neg_smul]
  rw [hsum0, smul_zero, sub_zero, EuclideanSpace.cross_add_right, hcross_sub,
    EuclideanSpace.cross_smul_right, e3_cross_e3_cross,
    EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right, hproj_term]
  module

/-- Pointwise equivalence between the Euler–Lagrange equation of `spinLagrangianGeneral` and the
generalized spin ODE with frequency `freqSign • ω` on planar equal-norm states. -/
theorem spinELResidual_eq_zero_iff_planar {N : ℕ} {ω : Fin N → ℝ} {lam freqSign : ℝ}
    {S v : SpinConfig N} (hcoplS : ∀ j : Fin N, ⟪e3, S j⟫ = 0)
    (hcoplv : ∀ j : Fin N, ⟪e3, v j⟫ = 0)
    (heqnorm : ∀ j k : Fin N, ‖S k‖ = ‖S j‖) (j : Fin N) :
    -(2 : ℝ) • e3.cross (v j) - (2 * freqSign * ω j) • S j +
        (2 * lam * ⟪e3, (spinMeanField N S).cross (S j)⟫) • S j -
        (lam / N) • ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k) = 0 ↔
      v j = spinRHS N (fun k ↦ freqSign * ω k) lam S j := by
  have hsum0 : ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [heqnorm j k, sub_self, zero_smul]
  have hJcopl : ⟪e3, spinMeanField N S⟫ = 0 := by
    rw [spinMeanField_def, inner_smul_right, inner_sum]
    simp [hcoplS]
  rw [vec_eq_zero_iff_e3_cross_and_inner, e3_cross_spinELResidual_eq (heqnorm j),
    projE3_eq_zero_of_perp (hcoplv j), sub_zero,
    projE3_cross_eq_self hJcopl (hcoplS j)]
  have hinner0 : ⟪e3, -(2 : ℝ) • e3.cross (v j) - (2 * freqSign * ω j) • S j +
      (2 * lam * ⟪e3, (spinMeanField N S).cross (S j)⟫) • S j -
      (lam / N) • ∑ k : Fin N, (‖S k‖ ^ 2 - ‖S j‖ ^ 2) • e3.cross (S k)⟫ = 0 := by
    rw [hsum0, smul_zero, sub_zero, inner_add_right, inner_sub_right,
      inner_smul_right, inner_smul_right, inner_smul_right, EuclideanSpace.inner_self_cross,
      hcoplS j]
    ring
  rw [hinner0, eq_self_iff_true, and_true,
    smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0), sub_sub, sub_eq_zero, spinRHS_def]

/-- Variational equivalence for `spinLagrangianGeneral` on `C²` planar equal-norm curves. -/
theorem isActionStationary_spinLagrangianGeneral_iff_planar {N : ℕ} {ω : Fin N → ℝ}
    {lam freqSign T : ℝ} {S : ℝ → SpinConfig N}
    (hS : ∀ t ∈ uIcc 0 T, ContDiffAt ℝ 2 S t)
    (hcopl : ∀ t ∈ uIoo 0 T, ∀ j : Fin N, ⟪e3, S t j⟫ = 0)
    (heqnorm : ∀ t ∈ uIoo 0 T, ∀ j k : Fin N, ‖S t k‖ = ‖S t j‖) :
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangianGeneral N ω lam freqSign x) S 0 T ↔
      ∀ t ∈ uIoo 0 T, ∀ j : Fin N,
        HasDerivAt (fun r ↦ S r j) (spinRHS N (fun k ↦ freqSign * ω k) lam (S t) j) t := by
  rw [isActionStationary_spinLagrangianGeneral_iff hS]
  refine forall₂_congr fun t ht ↦ ?_
  have hSdiff : DifferentiableAt ℝ S t := (hS t (uIoo_subset_uIcc_self ht)).differentiableAt
    (by norm_num)
  have hderiv : ∀ j : Fin N, HasDerivAt (fun r ↦ S r j) (deriv (fun r ↦ S r j) t) t := fun j ↦
    (differentiableAt_pi.mp hSdiff j).hasDerivAt
  have hcoplv : ∀ j : Fin N, ⟪e3, deriv (fun r ↦ S r j) t⟫ = 0 := fun j ↦ by
    have hconst : (fun r ↦ ⟪e3, S r j⟫) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun r hr ↦ hcopl r hr j
    have hd0 : HasDerivAt (fun r ↦ ⟪e3, S r j⟫) 0 t :=
      (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hconst
    have hd1 : HasDerivAt (fun r ↦ ⟪e3, S r j⟫) ⟪e3, deriv (fun r ↦ S r j) t⟫ t := by
      simpa using (hasDerivAt_const t e3).inner ℝ (hderiv j)
    exact hd1.unique hd0
  refine forall_congr' fun j ↦ ?_
  rw [spinELResidual_eq_zero_iff_planar (hcopl t ht) hcoplv (heqnorm t ht) j]
  exact ⟨fun h ↦ h ▸ hderiv j, fun h ↦ h.deriv⟩

/-- Repaired variational theorem: on `C²` planar equal-norm trajectories, stationarity of the
action for `spinLagrangian` is equivalent to solving the generalized spin Kuramoto equations. -/
theorem isActionStationary_spinLagrangian_iff_spinRHS {N : ℕ} {ω : Fin N → ℝ} {lam T : ℝ}
    {S : ℝ → SpinConfig N} (hS : ∀ t ∈ uIcc 0 T, ContDiffAt ℝ 2 S t)
    (hcopl : ∀ t ∈ uIoo 0 T, ∀ j : Fin N, ⟪e3, S t j⟫ = 0)
    (heqnorm : ∀ t ∈ uIoo 0 T, ∀ j k : Fin N, ‖S t k‖ = ‖S t j‖) :
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian N ω lam x) S 0 T ↔
      ∀ t ∈ uIoo 0 T, ∀ j : Fin N, HasDerivAt (fun r ↦ S r j) (spinRHS N ω lam (S t) j) t := by
  have h := isActionStationary_spinLagrangianGeneral_iff_planar (ω := ω) (lam := lam)
    (freqSign := 1) hS hcopl heqnorm
  simpa [spinLagrangian_def] using h

/-- Specialization of the repaired variational theorem to `C²` planar unit-spin trajectories. -/
theorem isActionStationary_spinLagrangian_iff_spinRHS_unit {N : ℕ} {ω : Fin N → ℝ} {lam T : ℝ}
    {S : ℝ → SpinConfig N} (hS : ∀ t ∈ uIcc 0 T, ContDiffAt ℝ 2 S t)
    (hplanar : ∀ t ∈ uIoo 0 T, ∀ j : Fin N, ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1) :
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian N ω lam x) S 0 T ↔
      ∀ t ∈ uIoo 0 T, ∀ j : Fin N, HasDerivAt (fun r ↦ S r j) (spinRHS N ω lam (S t) j) t :=
  isActionStationary_spinLagrangian_iff_spinRHS hS
    (fun t ht j ↦ (hplanar t ht j).1)
    (fun t ht j k ↦ by rw [(hplanar t ht k).2, (hplanar t ht j).2])

/-- On `C²` planar equal-norm trajectories, stationarity of `paperSpinLagrangian` is equivalent to
the opposite-frequency spin Kuramoto equations (`ω ↦ -ω`). -/
theorem isActionStationary_paperSpinLagrangian_iff_negFreq {N : ℕ} {ω : Fin N → ℝ} {lam T : ℝ}
    {S : ℝ → SpinConfig N} (hS : ∀ t ∈ uIcc 0 T, ContDiffAt ℝ 2 S t)
    (hcopl : ∀ t ∈ uIoo 0 T, ∀ j : Fin N, ⟪e3, S t j⟫ = 0)
    (heqnorm : ∀ t ∈ uIoo 0 T, ∀ j k : Fin N, ‖S t k‖ = ‖S t j‖) :
    TauCeti.IsActionStationary 2 (fun _ x ↦ paperSpinLagrangian N ω lam x) S 0 T ↔
      ∀ t ∈ uIoo 0 T, ∀ j : Fin N, HasDerivAt (fun r ↦ S r j) (spinRHS N (-ω) lam (S t) j) t := by
  have h := isActionStationary_spinLagrangianGeneral_iff_planar (ω := ω) (lam := lam)
    (freqSign := -1) hS hcopl heqnorm
  simpa [paperSpinLagrangian_def, neg_one_mul, Pi.neg_def] using h

end EulerLagrange

section ErrataAndNonVacuity

private theorem contDiff_planarSpin : ContDiff ℝ 2 planarSpin := by
  have hpi : ContDiff ℝ 2 (fun θ : ℝ ↦ (![Real.cos θ, Real.sin θ, (0 : ℝ)] : Fin 3 → ℝ)) := by
    refine contDiff_pi.mpr fun i ↦ ?_
    fin_cases i
    · simpa using (Real.contDiff_cos : ContDiff ℝ 2 Real.cos)
    · simpa using (Real.contDiff_sin : ContDiff ℝ 2 Real.sin)
    · simpa using (contDiff_const : ContDiff ℝ 2 fun _ : ℝ ↦ (0 : ℝ))
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-- Erratum counterexample for the frequency sign in `paperSpinLagrangian`: a single rotating
planar unit spin solves the spin Kuramoto equation and is stationary for `spinLagrangian`, yet is
not stationary for `paperSpinLagrangian`. -/
theorem erratum_thm6_sign_counterexample :
    let ω : Fin 1 → ℝ := ![1]
    let S : ℝ → SpinConfig 1 := fun t _ ↦ planarSpin t
    ContDiff ℝ 2 S ∧
    (∀ t j, ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1) ∧
    IsSpinSolution 1 ω 0 S ∧
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 1 ω 0 x) S 0 1 ∧
    ¬TauCeti.IsActionStationary 2 (fun _ x ↦ paperSpinLagrangian 1 ω 0 x) S 0 1 := by
  intro ω S
  have hC2 : ContDiff ℝ 2 S := contDiff_pi.mpr fun _ ↦ contDiff_planarSpin
  have hpl : ∀ t (j : Fin 1), ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1 := fun t _ ↦
    ⟨inner_e3_planarSpin t, norm_planarSpin t⟩
  have hsol : IsSpinSolution 1 ω 0 S := fun t j ↦ by
    fin_cases j
    simpa [S, ω, spinRHS_def] using hasDerivAt_planarSpin (hasDerivAt_id t)
  have hstat : TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 1 ω 0 x) S 0 1 :=
    (isActionStationary_spinLagrangian_iff_spinRHS_unit
      (fun t _ ↦ hC2.contDiffAt) (fun t _ j ↦ hpl t j)).mpr fun t _ j ↦ hsol t j
  have hnot : ¬TauCeti.IsActionStationary 2 (fun _ x ↦ paperSpinLagrangian 1 ω 0 x) S 0 1 := by
    intro hstat_paper
    have hneg := (isActionStationary_paperSpinLagrangian_iff_negFreq
      (fun t _ ↦ hC2.contDiffAt) (fun t _ j ↦ (hpl t j).1) (fun _ _ _ _ ↦ rfl)).mp hstat_paper
    have ht : (1 / 2 : ℝ) ∈ uIoo (0 : ℝ) 1 := by simp [uIoo]; norm_num
    have heq := (hsol (1 / 2) 0).unique (hneg (1 / 2) ht 0)
    simp only [S, ω, spinRHS_def, zero_smul, add_zero, Matrix.cons_val_zero, Pi.neg_apply,
      one_smul, neg_smul] at heq
    have hzero : e3.cross (planarSpin (1 / 2)) = 0 := by
      have h2 : (2 : ℝ) • e3.cross (planarSpin (1 / 2)) = 0 := by
        calc (2 : ℝ) • e3.cross (planarSpin (1 / 2))
            = e3.cross (planarSpin (1 / 2)) + e3.cross (planarSpin (1 / 2)) := two_smul ℝ _
          _ = e3.cross (planarSpin (1 / 2)) - -(e3.cross (planarSpin (1 / 2))) := by abel
          _ = 0 := sub_eq_zero.mpr heq
      exact (smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0)).mp h2
    have hnorm := norm_e3_cross_planarSpin (1 / 2)
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨hC2, hpl, hsol, hstat, hnot⟩

/-- Erratum counterexample for non-planar trajectories: the constant unit spin `S(t) = e₃` solves
the spin Kuramoto equation, yet is stationary for neither `paperSpinLagrangian` nor
`spinLagrangian`. -/
theorem erratum_thm6_nonplanar_counterexample :
    let ω : Fin 1 → ℝ := ![1]
    let S : ℝ → SpinConfig 1 := fun _ _ ↦ e3
    ContDiff ℝ 2 S ∧
    (∀ t j, ‖S t j‖ = 1) ∧
    IsSpinSolution 1 ω 0 S ∧
    ¬TauCeti.IsActionStationary 2 (fun _ x ↦ paperSpinLagrangian 1 ω 0 x) S 0 1 ∧
    ¬TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 1 ω 0 x) S 0 1 := by
  intro ω S
  have hC2 : ContDiff ℝ 2 S := contDiff_const
  have hunit : ∀ t (j : Fin 1), ‖S t j‖ = 1 := fun _ _ ↦ norm_e3
  have hsol : IsSpinSolution 1 ω 0 S := fun t j ↦ by
    fin_cases j
    simpa [S, ω, spinRHS_def, EuclideanSpace.cross_self] using hasDerivAt_const t e3
  have hnot_gen : ∀ s : ℝ, s ≠ 0 →
      ¬TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangianGeneral 1 ω 0 s x) S 0 1 := by
    intro s hs hstat
    have hEL := (isActionStationary_spinLagrangianGeneral_iff
      (fun t _ ↦ hC2.contDiffAt)).mp hstat
    have ht : (1 / 2 : ℝ) ∈ uIoo (0 : ℝ) 1 := by simp [uIoo]; norm_num
    have h0 := hEL (1 / 2) ht 0
    have h1 : -((2 * s) • e3) = 0 := by simpa [S, ω, cross_zero_right] using h0
    have hproj := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ ⟪e3, v⟫) h1
    simp only [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_e3, one_pow,
      mul_one, inner_zero_right] at hproj
    exact hs (by linarith)
  exact ⟨hC2, hunit, hsol, hnot_gen (-1) (by norm_num), hnot_gen 1 (by norm_num)⟩

/-- Erratum counterexample for unequal spin norms: two constant collinear planar spins of norms `1`
and `2` solve the coupled spin Kuramoto equation, yet fail stationarity for both `spinLagrangian`
and `paperSpinLagrangian` because the mean-field cross-coupling variation is nonzero. -/
theorem erratum_thm6_unequal_norm_counterexample :
    let ω : Fin 2 → ℝ := ![0, 0]
    let S : ℝ → SpinConfig 2 := fun _ ↦ ![planarSpin 0, (2 : ℝ) • planarSpin 0]
    ContDiff ℝ 2 S ∧
    (∀ t j, ⟪e3, S t j⟫ = 0) ∧
    (‖S 0 0‖ = 1 ∧ ‖S 0 1‖ = 2) ∧
    IsSpinSolution 2 ω 1 S ∧
    ¬TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 2 ω 1 x) S 0 1 ∧
    ¬TauCeti.IsActionStationary 2 (fun _ x ↦ paperSpinLagrangian 2 ω 1 x) S 0 1 := by
  intro ω S
  have hC2 : ContDiff ℝ 2 S := contDiff_const
  have hcopl : ∀ t (j : Fin 2), ⟪e3, S t j⟫ = 0 := fun _ j ↦ by
    fin_cases j
    · exact inner_e3_planarSpin 0
    · simp [S, inner_smul_right]
  have hnorm0 : ‖S 0 0‖ = 1 := by simp [S]
  have hnorm1 : ‖S 0 1‖ = 2 := by simp [S, norm_smul]
  have hJ : ∀ t, spinMeanField 2 (S t) = (3 / 2 : ℝ) • planarSpin 0 := fun _ ↦ by
    rw [spinMeanField_def, Fin.sum_univ_two]
    simp only [S, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat]
    module
  have hsol : IsSpinSolution 2 ω 1 S := fun t j ↦ by
    have hJcross : (spinMeanField 2 (S t)).cross (S t j) = 0 := by
      rw [hJ t]
      fin_cases j
      · simp [S, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self]
      · simp [S, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_right,
          EuclideanSpace.cross_self]
    have hrhs : spinRHS 2 ω 1 (S t) j = 0 := by
      rw [spinRHS_def, hJcross, cross_zero_right, smul_zero, add_zero]
      have hω0 : ω j = 0 := by fin_cases j <;> rfl
      rw [hω0, zero_smul]
    rw [hrhs]; exact hasDerivAt_const t (S t j)
  have hnot_gen : ∀ s : ℝ,
      ¬TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangianGeneral 2 ω 1 s x) S 0 1 := by
    intro s hstat
    have hEL := (isActionStationary_spinLagrangianGeneral_iff
      (fun t _ ↦ hC2.contDiffAt)).mp hstat
    have ht : (1 / 2 : ℝ) ∈ uIoo (0 : ℝ) 1 := by simp [uIoo]; norm_num
    have h0 := hEL (1 / 2) ht 0
    have hJc : (spinMeanField 2 (S (1 / 2))).cross (S (1 / 2) 0) = 0 := by
      rw [hJ (1 / 2)]; simp [S, EuclideanSpace.cross_smul_left, EuclideanSpace.cross_self]
    have hderiv0 : deriv (fun r ↦ S r 0) (1 / 2) = 0 := deriv_const _ _
    rw [hderiv0, cross_zero_right, hJc, inner_zero_right] at h0
    have hzero : e3.cross (planarSpin 0) = 0 := by
      have h1 : (2 : ℝ) ^ 2 - 1 = 0 ∨ e3.cross (planarSpin 0) = 0 := by
        simpa [S, ω, Fin.sum_univ_two, norm_smul, EuclideanSpace.cross_smul_right] using h0
      exact h1.resolve_left (by norm_num)
    have hnorm := norm_e3_cross_planarSpin 0
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  exact ⟨hC2, hcopl, ⟨hnorm0, hnorm1⟩, hsol, hnot_gen 1, hnot_gen (-1)⟩

/-- The skew quadratic form `v ↦ ⟪v, e₃ × v⟫` vanishes identically on `ℝ³`. -/
theorem inner_self_e3_cross (v : EuclideanSpace ℝ (Fin 3)) : ⟪v, e3.cross v⟫ = 0 :=
  EuclideanSpace.inner_cross_self e3 v

/-- Erratum verification for the concluding remark in `Thm_Lagrangian`: the Fréchet derivative of
`v ↦ ⟪v, e₃ × v⟫` is identically `0` everywhere on `ℝ³`, and in particular differs from
`2 e₃ × v` whenever `e₃ × v ≠ 0`. -/
theorem erratum_thm6_skew_quadratic_fderiv_zero :
    (∀ v : EuclideanSpace ℝ (Fin 3), ⟪v, e3.cross v⟫ = 0) ∧
    (∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, e3.cross w⟫) v = 0) ∧
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, e3.cross w⟫) (planarSpin 0) ≠
      innerSL ℝ ((2 : ℝ) • e3.cross (planarSpin 0)) := by
  have hfd : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, e3.cross w⟫) v = 0 := fun v ↦ by
    rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ ⟪w, e3.cross w⟫) = fun _ ↦ (0 : ℝ) from
      funext inner_self_e3_cross]
    exact (hasFDerivAt_const (0 : ℝ) v).fderiv
  refine ⟨inner_self_e3_cross, hfd, fun heq ↦ ?_⟩
  rw [hfd (planarSpin 0)] at heq
  have hval := DFunLike.congr_fun heq (e3.cross (planarSpin 0))
  simp only [zero_apply, innerSL_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_e3_cross_planarSpin] at hval
  norm_num at hval

/-- Intended-domain non-vacuity witness: a rotating two-oscillator planar unit-spin Kuramoto
solution with distinct frequencies `ω = ![1, 3 / 2]`, coupling `λ = 1`, and constant phase lag
`π / 6` is `C²`, satisfies `IsSpinSolution`, and is stationary for `spinLagrangian`. -/
theorem nonvacuity_rotating_two_spin_stationary :
    let ω : Fin 2 → ℝ := ![1, 3 / 2]
    let θ : ℝ → Fin 2 → ℝ := fun t ↦ ![(5 / 4 : ℝ) * t, (5 / 4 : ℝ) * t + Real.pi / 6]
    let S : ℝ → SpinConfig 2 := fun t j ↦ planarSpin (θ t j)
    ω 0 ≠ ω 1 ∧
    ContDiff ℝ 2 S ∧
    (∀ t j, ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1) ∧
    IsSpinSolution 2 ω 1 S ∧
    TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 2 ω 1 x) S 0 1 := by
  intro ω θ S
  have hωne : ω 0 ≠ ω 1 := by simp [ω]; norm_num
  have hC2 : ContDiff ℝ 2 S := by
    refine contDiff_pi.mpr fun j ↦ contDiff_planarSpin.comp ?_
    fin_cases j
    · exact contDiff_const.mul contDiff_id
    · exact (contDiff_const.mul contDiff_id).add contDiff_const
  have hpl : ∀ t (j : Fin 2), ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1 := fun t j ↦
    ⟨inner_e3_planarSpin (θ t j), norm_planarSpin (θ t j)⟩
  have hkur : IsKuramotoSolution 2 ω 1 θ := fun t j ↦ by
    fin_cases j
    · change HasDerivAt (fun s ↦ θ s 0) (kuramotoRHS 2 ω 1 (θ t) 0) t
      have hd : HasDerivAt (fun s ↦ θ s 0) (5 / 4 : ℝ) t := by
        simpa [θ] using (hasDerivAt_id t).const_mul (5 / 4 : ℝ)
      convert hd using 1
      rw [kuramotoRHS_def, Fin.sum_univ_two]
      simp only [ω, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, sub_self,
        Real.sin_zero, zero_add]
      rw [show (5 / 4 : ℝ) * t + Real.pi / 6 - (5 / 4 : ℝ) * t = Real.pi / 6 by ring,
        Real.sin_pi_div_six]
      norm_num
    · change HasDerivAt (fun s ↦ θ s 1) (kuramotoRHS 2 ω 1 (θ t) 1) t
      have hd : HasDerivAt (fun s ↦ θ s 1) (5 / 4 : ℝ) t := by
        simpa [θ] using ((hasDerivAt_id t).const_mul (5 / 4 : ℝ)).add_const (Real.pi / 6)
      convert hd using 1
      rw [kuramotoRHS_def, Fin.sum_univ_two]
      simp only [ω, θ, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, sub_self,
        Real.sin_zero, add_zero]
      rw [show (5 / 4 : ℝ) * t - ((5 / 4 : ℝ) * t + Real.pi / 6) = -(Real.pi / 6) by ring,
        Real.sin_neg, Real.sin_pi_div_six]
      norm_num
  have hsol : IsSpinSolution 2 ω 1 S := isSpinSolution_planarSpin_of_isKuramotoSolution hkur
  have hstat : TauCeti.IsActionStationary 2 (fun _ x ↦ spinLagrangian 2 ω 1 x) S 0 1 :=
    (isActionStationary_spinLagrangian_iff_spinRHS_unit
      (fun t _ ↦ hC2.contDiffAt) (fun t _ j ↦ hpl t j)).mpr fun t _ j ↦ hsol t j
  exact ⟨hωne, hC2, hpl, hsol, hstat⟩

end ErrataAndNonVacuity

end Papers.arxiv_2601_00113
