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

public import Papers.arxiv_2601_00113.Lagrangian
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Hamiltonian Structure of the Generalized Spin Kuramoto Model

This module formalizes Section 3.2.2 (`Thm_Hamiltonian`) of Kouchekian and Teodorescu
(`arXiv:2601.00113v2`), using the canonical Euclidean inner-product space
`SpinSpace N := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))` and the standard symplectic
form `TauCeti.stdSymplecticForm` on `SpinPhase N := SpinSpace N × SpinSpace N`.

## Main results

- `spinHamiltonian`: the phase-space Hamiltonian of Theorem 7 (`Thm_Hamiltonian`, `L853`–`L871`).
- `spinHamiltonian_eq_legendre_of_planar`, `spinHamiltonian_planar_unit_eq_energy`: exact match
  with the Legendre transform of the sign-repaired Lagrangian `spinLagrangian` on planar spins,
  and evaluation to the constant planar energy `E = -∑_j ω_j` (`L939`) on planar unit spins.
- `hasFDerivAt_spinHamiltonian`, `hamiltonianVectorField_spinHamiltonian`: exact Fréchet
  derivative and Hamiltonian vector field via `TauCeti.stdSymplecticForm_hamiltonianVectorField`.
- `isSpinHamiltonianSolution_of_isSpinSolution_planar_unit`,
  `isSpinSolution_of_isSpinHamiltonianSolution_planar_unit`: full bidirectional equivalence and
  global submanifold invariance (via Grönwall's inequality) for Theorem 7 under planar Kuramoto
  initial conditions.
- `erratum_thm7_gradS_L888_counterexample`: non-degenerate counterexample showing that the
  intermediate gradient expression in `L888` has the wrong sign and omits the `k = j` term.
- `nonvacuity_rotating_two_spin_hamiltonian`: explicit non-trivial rotating two-spin Hamiltonian
  trajectory with distinct frequencies and nonzero coupling.
-/

public section

namespace Papers.arxiv_2601_00113

open Finset Filter Set
open scoped RealInnerProductSpace Topology

/-- Euclidean inner-product configuration space `ℝ^{3N}` for `N` spins in `ℝ³`. -/
abbrev SpinSpace (N : ℕ) := PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3))

/-- Canonical phase space `ℝ^{3N} × ℝ^{3N}` of spin positions and conjugate momenta. -/
abbrev SpinPhase (N : ℕ) := SpinSpace N × SpinSpace N

/-- Canonical symplectic form on `SpinPhase N` inherited from `TauCeti.stdSymplecticForm`. -/
noncomputable def spinSymplecticForm (N : ℕ) : TauCeti.SymplecticForm (SpinPhase N) :=
  TauCeti.stdSymplecticForm (V := SpinSpace N)

theorem spinSymplecticForm_def (N : ℕ) :
    spinSymplecticForm N = TauCeti.stdSymplecticForm (V := SpinSpace N) := by rfl

section HamiltonianDefinitions

/-- The phase-space Hamiltonian of Theorem 7 (`Thm_Hamiltonian`, `L853`–`L871`). -/
noncomputable def spinHamiltonian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) : ℝ :=
  ∑ j : Fin N, (-(ω j / 2) * (‖x.1 j‖ ^ 2 + ‖x.2 j‖ ^ 2) +
    lam * ⟪(spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j), (x.2 j).cross (x.1 j)⟫)

theorem spinHamiltonian_def (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) :
    spinHamiltonian N ω lam x =
      ∑ j : Fin N, (-(ω j / 2) * (‖x.1 j‖ ^ 2 + ‖x.2 j‖ ^ 2) +
        lam * ⟪(spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j), (x.2 j).cross (x.1 j)⟫) := by
  rfl

/-- Exact partial gradient `∇_P H` of `spinHamiltonian` (`L880`). -/
noncomputable def spinHamiltonianGradP (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) :
    SpinSpace N :=
  WithLp.toLp 2 fun j ↦
    -(ω j) • x.2 j + lam • (x.1 j).cross ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j))

theorem spinHamiltonianGradP_apply (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N)
    (j : Fin N) :
    spinHamiltonianGradP N ω lam x j =
      -(ω j) • x.2 j +
        lam • (x.1 j).cross ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)) := by
  rfl

/-- Exact partial gradient `∇_S H` of `spinHamiltonian` (correcting the sign and `k = j` omission
in `L888`). -/
noncomputable def spinHamiltonianGradS (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) :
    SpinSpace N :=
  WithLp.toLp 2 fun j ↦
    -(ω j) • x.1 j +
      lam • ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)).cross (x.2 j) +
      lam • ((x.2 j).cross (x.1 j)).cross (spinMeanField N (WithLp.ofLp x.1)) +
      (lam / N) • ∑ k : Fin N, (x.1 k).cross ((x.2 k).cross (x.1 k))

theorem spinHamiltonianGradS_apply (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N)
    (j : Fin N) :
    spinHamiltonianGradS N ω lam x j =
      -(ω j) • x.1 j +
        lam • ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)).cross (x.2 j) +
        lam • ((x.2 j).cross (x.1 j)).cross (spinMeanField N (WithLp.ofLp x.1)) +
        (lam / N) • ∑ k : Fin N, (x.1 k).cross ((x.2 k).cross (x.1 k)) := by
  rfl

/-- Cross product `(S × e₃) × S = ‖S‖² e₃ - ⟪e₃, S⟫ S`. -/
theorem spinDual_cross_self (v : EuclideanSpace ℝ (Fin 3)) :
    (spinDual v).cross v = ‖v‖ ^ 2 • e3 - ⟪e3, v⟫ • v := by
  rw [spinDual_def, EuclideanSpace.cross_cross_left, real_inner_self_eq_norm_sq, real_inner_comm]

/-- On planar vectors `v ⊥ e₃`, `(v × e₃) × v = ‖v‖² e₃`. -/
theorem spinDual_cross_self_of_perp {v : EuclideanSpace ℝ (Fin 3)} (hv : ⟪e3, v⟫ = 0) :
    (spinDual v).cross v = ‖v‖ ^ 2 • e3 := by
  rw [spinDual_cross_self, hv, zero_smul, sub_zero]

/-- On planar spins with canonical momentum `P_j = S_j × e₃`, `spinHamiltonian` equals the exact
Legendre transform of the sign-repaired Lagrangian `spinLagrangian`. -/
theorem spinHamiltonian_eq_legendre_of_planar {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S P : SpinSpace N} (hcopl : ∀ j : Fin N, ⟪e3, S j⟫ = 0)
    (hP : ∀ j : Fin N, P j = spinDual (S j)) (v : SpinConfig N) :
    spinHamiltonian N ω lam (S, P) =
      (∑ j : Fin N, ⟪spinDual (S j), v j⟫) - spinLagrangian N ω lam (WithLp.ofLp S, v) := by
  rw [spinHamiltonian_def, legendre_spinLagrangian_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hP j, norm_spinDual_of_perp (hcopl j), spinDual_cross_self_of_perp (hcopl j),
    inner_smul_right, real_inner_comm]
  ring

/-- Planar reduction of the Hamiltonian (`L936`–`L940`): on planar unit spins with canonical
momentum `P_j = S_j × e₃`, the total energy is the constant `E = -∑_j ω_j`. -/
theorem spinHamiltonian_planar_unit_eq_energy {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S P : SpinSpace N} (hcopl : ∀ j : Fin N, ⟪e3, S j⟫ = 0)
    (hunit : ∀ j : Fin N, ‖S j‖ = 1) (hP : ∀ j : Fin N, P j = spinDual (S j)) :
    spinHamiltonian N ω lam (S, P) = -∑ j : Fin N, ω j := by
  rw [spinHamiltonian_eq_legendre_of_planar hcopl hP (fun _ ↦ 0), legendre_spinLagrangian_eq]
  have hsum_zero : ∑ j : Fin N,
      lam * ‖S j‖ ^ 2 * ⟪e3, (spinMeanField N (WithLp.ofLp S)).cross (S j)⟫ = 0 := by
    have h1 : ∀ j : Fin N,
        lam * ‖S j‖ ^ 2 * ⟪e3, (spinMeanField N (WithLp.ofLp S)).cross (S j)⟫ =
          lam * ⟪e3.cross (spinMeanField N (WithLp.ofLp S)), S j⟫ := fun j ↦ by
      rw [hunit j, one_pow, mul_one, ← inner_e3_cross_eq_inner_cross]
    simp_rw [h1, ← Finset.mul_sum, ← inner_sum]
    have hsumS : ∑ j : Fin N, S j = (N : ℝ) • spinMeanField N (WithLp.ofLp S) := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
        rw [spinMeanField_def, smul_smul, mul_inv_cancel₀ hNR, one_smul]
    rw [hsumS, inner_smul_right, real_inner_comm, EuclideanSpace.inner_cross_self, mul_zero,
      mul_zero]
  rw [Finset.sum_add_distrib, hsum_zero, add_zero, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hunit j]; ring

end HamiltonianDefinitions

section FrechetAndVectorField

private theorem inner_cross_cyclic (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b.cross c⟫ = ⟪c.cross a, b⟫ := by
  rw [← EuclideanSpace.tripleProd_def, EuclideanSpace.tripleProd_cyclic,
    EuclideanSpace.tripleProd_def, real_inner_comm]

private theorem inner_cross_cyclic_right (a b c : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, b.cross c⟫ = ⟪a.cross b, c⟫ := by
  rw [inner_cross_cyclic, real_inner_comm, inner_cross_cyclic]

private theorem norm_cross_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u.cross v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖u.cross v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_cross]; nlinarith [sq_nonneg ⟪u, v⟫]
  nlinarith [norm_nonneg (u.cross v), mul_nonneg (norm_nonneg u) (norm_nonneg v)]

private noncomputable def crossBL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
    EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ u.cross v
          map_add' := fun v w ↦ EuclideanSpace.cross_add_right u v w
          map_smul' := fun r v ↦ EuclideanSpace.cross_smul_right r u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ EuclideanSpace.cross_add_left u₁ u₂ v
      map_smul' := fun r u ↦ LinearMap.ext fun v ↦ EuclideanSpace.cross_smul_left r u v }
    1 (fun u v ↦ by simpa [one_mul] using norm_cross_le u v)

private theorem crossBL_apply (u v : EuclideanSpace ℝ (Fin 3)) : crossBL u v = u.cross v := by rfl

private theorem cross_sub_left (u₁ u₂ v : EuclideanSpace ℝ (Fin 3)) :
    (u₁ - u₂).cross v = u₁.cross v - u₂.cross v := by
  rw [sub_eq_add_neg, EuclideanSpace.cross_add_left, ← neg_one_smul ℝ u₂,
    EuclideanSpace.cross_smul_left, neg_one_smul, ← sub_eq_add_neg]

private theorem cross_sub_right (u v₁ v₂ : EuclideanSpace ℝ (Fin 3)) :
    u.cross (v₁ - v₂) = u.cross v₁ - u.cross v₂ := by
  simpa [crossBL_apply] using map_sub (crossBL u) v₁ v₂

private theorem cross_neg_left (u v : EuclideanSpace ℝ (Fin 3)) :
    (-u).cross v = -(u.cross v) := by
  rw [← neg_one_smul ℝ u, EuclideanSpace.cross_smul_left, neg_one_smul]

private noncomputable def toSpinSpaceCLM (N : ℕ) : SpinConfig N →L[ℝ] SpinSpace N :=
  (WithLp.linearEquiv 2 ℝ (SpinConfig N)).symm.toContinuousLinearMap

private theorem toSpinSpaceCLM_apply (N : ℕ) (S : SpinConfig N) :
    toSpinSpaceCLM N S = WithLp.toLp 2 S := by rfl

private noncomputable def projSpinCLM (N : ℕ) (j : Fin N) :
    SpinSpace N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).comp
    (WithLp.linearEquiv 2 ℝ (SpinConfig N)).toContinuousLinearMap

private theorem projSpinCLM_apply (N : ℕ) (j : Fin N) (S : SpinSpace N) :
    projSpinCLM N j S = S j := by rfl

private noncomputable def meanFieldSpinCLM (N : ℕ) :
    SpinSpace N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (N : ℝ)⁻¹ • ∑ k : Fin N, projSpinCLM N k

private theorem meanFieldSpinCLM_apply (N : ℕ) (S : SpinSpace N) :
    meanFieldSpinCLM N S = spinMeanField N (WithLp.ofLp S) := by
  simp [meanFieldSpinCLM, projSpinCLM_apply, spinMeanField_def]

private theorem hasFDerivAt_cross_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin 3)} {f' g' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ (f y).cross (g y))
      ((crossBL.flip (g x)).comp f' + (crossBL (f x)).comp g') x := by
  have h := (crossBL.isBoundedBilinearMap.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  have heq : ((crossBL.isBoundedBilinearMap.deriv (f x, g x)).comp (f'.prod g')) =
      (crossBL.flip (g x)).comp f' + (crossBL (f x)).comp g' :=
    ContinuousLinearMap.ext fun v ↦ by simp [crossBL_apply]; abel
  rw [heq] at h
  exact h

/-- Inner product on `SpinSpace N` expands as the coordinate sum `∑ j, ⟪u j, v j⟫`. -/
theorem inner_spinSpace_eq_sum {N : ℕ} (u v : SpinSpace N) :
    ⟪u, v⟫ = ∑ j : Fin N, ⟪u j, v j⟫ := by
  rw [PiLp.inner_apply]

/-- Exact Fréchet derivative of `spinHamiltonian` at every point `x : SpinPhase N`. -/
theorem hasFDerivAt_spinHamiltonian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) :
    HasFDerivAt (spinHamiltonian N ω lam)
      ((innerSL ℝ (spinHamiltonianGradS N ω lam x)).coprod
        (innerSL ℝ (spinHamiltonianGradP N ω lam x))) x := by
  have hfst : HasFDerivAt (fun y : SpinPhase N ↦ y.1)
      (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N)) x := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun y : SpinPhase N ↦ y.2)
      (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N)) x := hasFDerivAt_snd
  have hSj : ∀ j : Fin N, HasFDerivAt (fun y : SpinPhase N ↦ y.1 j)
      ((projSpinCLM N j).comp (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N))) x :=
    fun j ↦ (projSpinCLM N j).hasFDerivAt.comp x hfst
  have hPj : ∀ j : Fin N, HasFDerivAt (fun y : SpinPhase N ↦ y.2 j)
      ((projSpinCLM N j).comp (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N))) x :=
    fun j ↦ (projSpinCLM N j).hasFDerivAt.comp x hsnd
  have hJ : HasFDerivAt (fun y : SpinPhase N ↦ spinMeanField N (WithLp.ofLp y.1))
      ((meanFieldSpinCLM N).comp (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N))) x := by
    have h := (meanFieldSpinCLM N).hasFDerivAt.comp x hfst
    convert h using 1
    funext y; exact (meanFieldSpinCLM_apply N y.1).symm
  have hterm : ∀ j : Fin N, HasFDerivAt
      (fun y : SpinPhase N ↦ -(ω j / 2) * (‖y.1 j‖ ^ 2 + ‖y.2 j‖ ^ 2) +
        lam * ⟪(spinMeanField N (WithLp.ofLp y.1)).cross (y.1 j), (y.2 j).cross (y.1 j)⟫)
      ((-(ω j / 2)) • (2 • (innerSL ℝ (x.1 j)).comp ((projSpinCLM N j).comp
          (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N))) +
        2 • (innerSL ℝ (x.2 j)).comp ((projSpinCLM N j).comp
          (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N)))) +
        lam • ((innerSL ℝ ((x.2 j).cross (x.1 j))).comp
            ((crossBL.flip (x.1 j)).comp ((meanFieldSpinCLM N).comp
                (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N))) +
              (crossBL (spinMeanField N (WithLp.ofLp x.1))).comp ((projSpinCLM N j).comp
                (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N)))) +
          (innerSL ℝ ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j))).comp
            ((crossBL.flip (x.1 j)).comp ((projSpinCLM N j).comp
                (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N))) +
              (crossBL (x.2 j)).comp ((projSpinCLM N j).comp
                (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N)))))) x := fun j ↦ by
    have hnormS : HasFDerivAt (fun y : SpinPhase N ↦ ‖y.1 j‖ ^ 2)
        (2 • (innerSL ℝ (x.1 j)).comp ((projSpinCLM N j).comp
          (ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N)))) x := by
      have h := (hSj j).inner ℝ (hSj j)
      have heq : (fun y : SpinPhase N ↦ ‖y.1 j‖ ^ 2) = fun y ↦ ⟪y.1 j, y.1 j⟫ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq (y.1 j)).symm
      rw [heq]
      convert h using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, projSpinCLM_apply]
      rw [real_inner_comm (v.1 j)]; ring
    have hnormP : HasFDerivAt (fun y : SpinPhase N ↦ ‖y.2 j‖ ^ 2)
        (2 • (innerSL ℝ (x.2 j)).comp ((projSpinCLM N j).comp
          (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N)))) x := by
      have h := (hPj j).inner ℝ (hPj j)
      have heq : (fun y : SpinPhase N ↦ ‖y.2 j‖ ^ 2) = fun y ↦ ⟪y.2 j, y.2 j⟫ :=
        funext fun y ↦ (real_inner_self_eq_norm_sq (y.2 j)).symm
      rw [heq]
      convert h using 1
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
        innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, ContinuousLinearMap.prod_apply,
        fderivInnerCLM_apply, projSpinCLM_apply]
      rw [real_inner_comm (v.2 j)]; ring
    have hc1 := hasFDerivAt_cross_comp hJ (hSj j)
    have hc2 := hasFDerivAt_cross_comp (hPj j) (hSj j)
    have hpart1 := (hnormS.add hnormP).const_mul (-(ω j / 2))
    have hpart2 := (hc1.inner ℝ hc2).const_mul lam
    convert hpart1.add hpart2 using 1
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
      projSpinCLM_apply, meanFieldSpinCLM_apply, crossBL_apply, smul_eq_mul]
    rw [real_inner_comm ((x.2 j).cross (x.1 j))]
    ring
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hterm j)
  change HasFDerivAt (fun y ↦ ∑ j : Fin N, _) _ x
  convert hsum using 1
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.coprod_apply, FunLike.coe_sum, Finset.sum_apply,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, projSpinCLM_apply, meanFieldSpinCLM_apply, crossBL_apply,
    smul_eq_mul, inner_spinSpace_eq_sum]
  have hgradS_expand : ∑ j : Fin N, ⟪spinHamiltonianGradS N ω lam x j, v.1 j⟫ =
      ∑ j : Fin N, (-(ω j) * ⟪x.1 j, v.1 j⟫ +
        lam * ⟪((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)).cross (x.2 j), v.1 j⟫ +
        lam * ⟪((x.2 j).cross (x.1 j)).cross (spinMeanField N (WithLp.ofLp x.1)), v.1 j⟫) +
      lam * ∑ k : Fin N, ⟪(x.1 k).cross ((x.2 k).cross (x.1 k)),
        spinMeanField N (WithLp.ofLp v.1)⟫ := by
    have htermS : ∀ j : Fin N, ⟪spinHamiltonianGradS N ω lam x j, v.1 j⟫ =
        (-(ω j) * ⟪x.1 j, v.1 j⟫ +
          lam * ⟪((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)).cross (x.2 j), v.1 j⟫ +
          lam * ⟪((x.2 j).cross (x.1 j)).cross (spinMeanField N (WithLp.ofLp x.1)), v.1 j⟫) +
        (lam / N) * ∑ k : Fin N, ⟪(x.1 k).cross ((x.2 k).cross (x.1 k)), v.1 j⟫ := fun j ↦ by
      rw [spinHamiltonianGradS_apply, inner_add_left, inner_add_left, inner_add_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        sum_inner]
    simp_rw [htermS, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [spinMeanField_def, inner_smul_right, inner_sum, div_eq_mul_inv, mul_assoc]
  have hgradP_expand : ∑ j : Fin N, ⟪spinHamiltonianGradP N ω lam x j, v.2 j⟫ =
      ∑ j : Fin N, (-(ω j) * ⟪x.2 j, v.2 j⟫ +
        lam * ⟪(x.1 j).cross ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)), v.2 j⟫) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [spinHamiltonianGradP_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  rw [hgradS_expand, hgradP_expand, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc1 : ⟪(x.2 j).cross (x.1 j), (spinMeanField N (WithLp.ofLp v.1)).cross (x.1 j)⟫ =
      ⟪(x.1 j).cross ((x.2 j).cross (x.1 j)), spinMeanField N (WithLp.ofLp v.1)⟫ :=
    inner_cross_cyclic _ _ _
  have hc2 : ⟪(x.2 j).cross (x.1 j), (spinMeanField N (WithLp.ofLp x.1)).cross (v.1 j)⟫ =
      ⟪((x.2 j).cross (x.1 j)).cross (spinMeanField N (WithLp.ofLp x.1)), v.1 j⟫ :=
    inner_cross_cyclic_right _ _ _
  have hc3 : ⟪(spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j), (v.2 j).cross (x.1 j)⟫ =
      ⟪(x.1 j).cross ((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)), v.2 j⟫ :=
    inner_cross_cyclic _ _ _
  have hc4 : ⟪(spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j), (x.2 j).cross (v.1 j)⟫ =
      ⟪((spinMeanField N (WithLp.ofLp x.1)).cross (x.1 j)).cross (x.2 j), v.1 j⟫ :=
    inner_cross_cyclic_right _ _ _
  rw [inner_add_right, inner_add_right, hc1, hc2, hc3, hc4]
  ring

/-- The Hamiltonian vector field of `spinHamiltonian` for `spinSymplecticForm` is
`(∇_P H, -∇_S H)` via `TauCeti.stdSymplecticForm_hamiltonianVectorField`. -/
theorem hamiltonianVectorField_spinHamiltonian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ)
    (x : SpinPhase N) :
    (spinSymplecticForm N).hamiltonianVectorField (spinHamiltonian N ω lam) x =
      (spinHamiltonianGradP N ω lam x, -spinHamiltonianGradS N ω lam x) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField (hasFDerivAt_spinHamiltonian N ω lam x)

/-- Differentiability of `spinHamiltonian` at every phase-space point. -/
theorem differentiableAt_spinHamiltonian (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (x : SpinPhase N) :
    DifferentiableAt ℝ (spinHamiltonian N ω lam) x :=
  (hasFDerivAt_spinHamiltonian N ω lam x).differentiableAt

end FrechetAndVectorField

section HamiltonEquationsAndTheorem7

/-- A differentiable phase-space trajectory `γ : ℝ → SpinPhase N` satisfies Hamilton's equations
for `spinHamiltonian` under the canonical symplectic form `spinSymplecticForm N`. -/
def IsSpinHamiltonianSolution (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (γ : ℝ → SpinPhase N) : Prop :=
  ∀ t : ℝ, HasDerivAt γ
    ((spinSymplecticForm N).hamiltonianVectorField (spinHamiltonian N ω lam) (γ t)) t

@[simp]
theorem isSpinHamiltonianSolution_iff (N : ℕ) (ω : Fin N → ℝ) (lam : ℝ) (γ : ℝ → SpinPhase N) :
    IsSpinHamiltonianSolution N ω lam γ ↔
      ∀ t : ℝ,
        HasDerivAt (fun s ↦ (γ s).1) (spinHamiltonianGradP N ω lam (γ t)) t ∧
        HasDerivAt (fun s ↦ (γ s).2) (-spinHamiltonianGradS N ω lam (γ t)) t := by
  refine forall_congr' fun t ↦ ?_
  rw [hamiltonianVectorField_spinHamiltonian]
  refine ⟨fun h ↦ ⟨(ContinuousLinearMap.fst ℝ (SpinSpace N) (SpinSpace N)).hasFDerivAt
      |>.comp_hasDerivAt t h,
    (ContinuousLinearMap.snd ℝ (SpinSpace N) (SpinSpace N)).hasFDerivAt.comp_hasDerivAt t h⟩,
    fun ⟨h1, h2⟩ ↦ h1.prodMk h2⟩

/-- Conservation of Hamiltonian energy along any Hamiltonian trajectory, via
`TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField`. -/
theorem spinHamiltonian_eq_const_of_isSpinHamiltonianSolution {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {γ : ℝ → SpinPhase N} (hγ : IsSpinHamiltonianSolution N ω lam γ) (t : ℝ) :
    spinHamiltonian N ω lam (γ t) = spinHamiltonian N ω lam (γ 0) :=
  (spinSymplecticForm N).apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
    isPreconnected_univ (fun s _ ↦ (hγ s).hasDerivWithinAt)
    (fun s _ ↦ differentiableAt_spinHamiltonian N ω lam (γ s)) (Set.mem_univ 0) (Set.mem_univ t)

/-- Whenever `P_j = S_j × e₃`, the position equation `∇_{P_j} H` equals `spinRHS` (`L880`). -/
theorem spinHamiltonianGradP_eq_spinRHS_of_dual {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S P : SpinSpace N} (hP : ∀ j : Fin N, P j = spinDual (S j)) (j : Fin N) :
    spinHamiltonianGradP N ω lam (S, P) j = spinRHS N ω lam (WithLp.ofLp S) j := by
  rw [spinHamiltonianGradP_apply, hP j, spinDual_def, EuclideanSpace.cross_anticomm e3 (S j),
    smul_neg, neg_smul, neg_neg, spinRHS_def]

/-- Pure algebraic vector identity on `ℝ³` decomposing `e₃ × J - ⟪u, J⟫ (e₃ × u) - ⟪J, u × e₃⟫ u`
into explicit multiples of `‖u‖² - 1` and `⟪e₃, u⟫`. -/
theorem cross_e3_residual_identity (u v : EuclideanSpace ℝ (Fin 3)) :
    e3.cross v - ⟪u, v⟫ • e3.cross u - ⟪v, spinDual u⟫ • u =
      (1 - ‖u‖ ^ 2 + ⟪e3, u⟫ ^ 2) • e3.cross v -
        (⟪e3, v⟫ * ⟪e3, u⟫) • e3.cross u -
        (⟪v, spinDual u⟫ * ⟪e3, u⟫) • e3 := by
  have hnorm : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]
  have huv : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_three]; ring
  have hvd : ⟪v, spinDual u⟫ = v 0 * u 1 - v 1 * u 0 := by
    rw [spinDual_def, cross_e3, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_three]; ring
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_cross, inner_e3_left, hnorm, huv,
    hvd]
  fin_cases i <;> simp [e3_def] <;> ring

private theorem sum_e3_cross {N : ℕ} (S : SpinSpace N) :
    ∑ k : Fin N, e3.cross (S k) = e3.cross (∑ k : Fin N, S k) := by
  classical
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty =>
    ext i; rw [Finset.sum_empty, Finset.sum_empty, EuclideanSpace.cross_def]
    fin_cases i <;> simp [crossProduct]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, EuclideanSpace.cross_add_right, ih]

/-- On planar unit spins (`S_j ⊥ e₃`, `‖S_j‖ = 1`) with canonical momentum `P_j = S_j × e₃`,
`-∇_{S_j} H` equals `spinDual (spinRHS_j)` (completing the proof of Theorem 7). -/
theorem neg_spinHamiltonianGradS_eq_spinDual_spinRHS_of_planar_unit {N : ℕ} {ω : Fin N → ℝ}
    {lam : ℝ} {S P : SpinSpace N} (hcopl : ∀ j : Fin N, ⟪e3, S j⟫ = 0)
    (hunit : ∀ j : Fin N, ‖S j‖ = 1) (hP : ∀ j : Fin N, P j = spinDual (S j)) (j : Fin N) :
    -(spinHamiltonianGradS N ω lam (S, P) j) = spinDual (spinRHS N ω lam (WithLp.ofLp S) j) := by
  set J := spinMeanField N (WithLp.ofLp S)
  have hgradS : spinHamiltonianGradS N ω lam (S, P) j =
      -(ω j) • S j + (lam * ⟪J, spinDual (S j)⟫) • S j := by
    rw [spinHamiltonianGradS_apply, hP j]
    have h1 : (J.cross (S j)).cross (spinDual (S j)) = ⟪J, spinDual (S j)⟫ • S j := by
      rw [EuclideanSpace.cross_cross_left, inner_self_spinDual, zero_smul, sub_zero]
    have h2 : ((spinDual (S j)).cross (S j)).cross J = e3.cross J := by
      rw [spinDual_cross_self_of_perp (hcopl j), hunit j, one_pow, one_smul]
    have h3 : (lam / N) • ∑ k : Fin N, (S k).cross ((P k).cross (S k)) = -(lam • e3.cross J) := by
      have hterm : ∀ k : Fin N, (S k).cross ((P k).cross (S k)) = -(e3.cross (S k)) := fun k ↦ by
        rw [hP k, spinDual_cross_self_of_perp (hcopl k), hunit k, one_pow, one_smul,
          EuclideanSpace.cross_anticomm]
      simp_rw [hterm, Finset.sum_neg_distrib, smul_neg, sum_e3_cross]
      rw [div_eq_mul_inv, mul_smul, ← EuclideanSpace.cross_smul_right]; rfl
    rw [h1, h2, h3, smul_smul]; abel
  have hrhs_dual : spinDual (spinRHS N ω lam (WithLp.ofLp S) j) =
      ω j • S j - (lam * ⟪J, spinDual (S j)⟫) • S j := by
    rw [spinDual_def, EuclideanSpace.cross_anticomm e3 (spinRHS N ω lam (WithLp.ofLp S) j),
      spinRHS_def, EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
      EuclideanSpace.cross_smul_right, e3_cross_e3_cross, projE3_eq_zero_of_perp (hcopl j),
      zero_sub, smul_neg]
    have hterm2 : e3.cross ((S j).cross (J.cross (S j))) = ⟪J, spinDual (S j)⟫ • S j := by
      rw [EuclideanSpace.cross_cross_right, hcopl j, zero_smul, sub_zero, inner_cross_cyclic,
        ← spinDual_def, real_inner_comm]
    rw [hterm2, smul_smul]; abel
  rw [hgradS, hrhs_dual]; module

/-- Forward direction of Theorem 7 (`Thm_Hamiltonian`, `L850`–`L940`): any generalized spin Kuramoto
solution with planar unit initial conditions lifts via `P_j(t) = S_j(t) × e₃` to a solution of
Hamilton's equations for `spinHamiltonian` under `spinSymplecticForm`, with constant planar energy
`E = -∑_j ω_j`. -/
theorem isSpinHamiltonianSolution_of_isSpinSolution_planar_unit {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {S : ℝ → SpinConfig N} (hS : IsSpinSolution N ω lam S)
    (hcopl0 : ∀ j : Fin N, ⟪e3, S 0 j⟫ = 0) (hunit0 : ∀ j : Fin N, ‖S 0 j‖ = 1) :
    let γ : ℝ → SpinPhase N := fun t ↦
      (WithLp.toLp 2 (S t), WithLp.toLp 2 fun j ↦ spinDual (S t j))
    IsSpinHamiltonianSolution N ω lam γ ∧
    ∀ t : ℝ, spinHamiltonian N ω lam (γ t) = -∑ j : Fin N, ω j := by
  intro γ
  have hinv : ∀ t (j : Fin N), ⟪e3, S t j⟫ = 0 ∧ ‖S t j‖ = 1 :=
    coplanar_unit_of_isSpinSolution hS hcopl0 hunit0
  have hS_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).1)
      (WithLp.toLp 2 fun j ↦ spinRHS N ω lam (S t) j) t := fun t ↦ by
    have hpi : HasDerivAt S (fun j ↦ spinRHS N ω lam (S t) j) t := hasDerivAt_pi.mpr fun j ↦ hS t j
    change HasDerivAt (⇑(toSpinSpaceCLM N) ∘ S) _ t
    exact (toSpinSpaceCLM N).hasFDerivAt.comp_hasDerivAt t hpi
  have hP_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ (γ s).2)
      (WithLp.toLp 2 fun j ↦ spinDual (spinRHS N ω lam (S t) j)) t := fun t ↦ by
    have hpi : HasDerivAt (fun s j ↦ spinDual (S s j))
        (fun j ↦ spinDual (spinRHS N ω lam (S t) j)) t :=
      hasDerivAt_pi.mpr fun j ↦ by
        change HasDerivAt (⇑(crossBL.flip e3) ∘ fun s ↦ S s j) _ t
        exact (crossBL.flip e3).hasFDerivAt.comp_hasDerivAt t (hS t j)
    change HasDerivAt (⇑(toSpinSpaceCLM N) ∘ fun s j ↦ spinDual (S s j)) _ t
    exact (toSpinSpaceCLM N).hasFDerivAt.comp_hasDerivAt t hpi
  have hHam : IsSpinHamiltonianSolution N ω lam γ := by
    rw [isSpinHamiltonianSolution_iff]
    intro t
    have hPeq : ∀ k : Fin N, (γ t).2 k = spinDual ((γ t).1 k) := fun _ ↦ rfl
    have hgradP_eq : spinHamiltonianGradP N ω lam (γ t) =
        WithLp.toLp 2 fun j ↦ spinRHS N ω lam (S t) j :=
      PiLp.ext fun j ↦ spinHamiltonianGradP_eq_spinRHS_of_dual hPeq j
    have hgradS_eq : -spinHamiltonianGradS N ω lam (γ t) =
        WithLp.toLp 2 fun j ↦ spinDual (spinRHS N ω lam (S t) j) :=
      PiLp.ext fun j ↦ by
        rw [PiLp.neg_apply]
        exact neg_spinHamiltonianGradS_eq_spinDual_spinRHS_of_planar_unit
          (S := (γ t).1) (P := (γ t).2)
          (fun k ↦ (hinv t k).1) (fun k ↦ (hinv t k).2) hPeq j
    rw [hgradP_eq, hgradS_eq]
    exact ⟨hS_deriv t, hP_deriv t⟩
  refine ⟨hHam, fun t ↦ ?_⟩
  exact spinHamiltonian_planar_unit_eq_energy (fun k ↦ (hinv t k).1) (fun k ↦ (hinv t k).2)
    (fun _ ↦ rfl)

private abbrev PlanarConstraint (N : ℕ) :=
  (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin 3))

private noncomputable def planarConstraintOf (N : ℕ) (x : SpinPhase N) : PlanarConstraint N :=
  (fun j ↦ ⟪e3, x.1 j⟫, fun j ↦ ‖x.1 j‖ ^ 2 - 1, fun j ↦ x.2 j - spinDual (x.1 j))

/-- Exact decomposition of `-(∇_{S_j} H + (∇_{P_j} H) × e₃)` in terms of the three constraint
residuals `(r₁, r₂, r₃) = (⟪e₃, S_k⟫, ‖S_k‖² - 1, P_k - S_k × e₃)`. -/
private theorem momentum_constraint_deriv_formula {N : ℕ} (ω : Fin N → ℝ) (lam : ℝ)
    (S P : SpinSpace N) (j : Fin N) :
    let J := spinMeanField N (WithLp.ofLp S)
    let r1 : Fin N → ℝ := fun k ↦ ⟪e3, S k⟫
    let r2 : Fin N → ℝ := fun k ↦ ‖S k‖ ^ 2 - 1
    let r3 : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦ P k - spinDual (S k)
    (-(spinHamiltonianGradS N ω lam (S, P) j)) -
        spinDual (spinHamiltonianGradP N ω lam (S, P) j) =
      ω j • (spinDual (r3 j) + r1 j • e3) -
      lam • (J.cross (S j)).cross (r3 j) -
      lam • ((r3 j).cross (S j)).cross J -
      (lam / N) • ∑ k : Fin N, (S k).cross ((r3 k).cross (S k)) -
      lam • (r2 j • e3.cross J - r1 j • (S j).cross J) -
      (lam / N) • ∑ k : Fin N, r2 k • (S k).cross e3 +
      lam • ((r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
        (⟪J, spinDual (S j)⟫ * r1 j) • e3) := by
  intro J r1 r2 r3
  have hPeq : ∀ k : Fin N, P k = spinDual (S k) + r3 k := fun k ↦ by simp [r3]
  have hPcross : ∀ k : Fin N, (P k).cross (S k) =
      e3 + r2 k • e3 - r1 k • S k + (r3 k).cross (S k) := fun k ↦ by
    rw [hPeq k, EuclideanSpace.cross_add_left, spinDual_cross_self,
      show ‖S k‖ ^ 2 = 1 + r2 k by simp [r2], add_smul, one_smul]
  have hterm1 : (J.cross (S j)).cross (P j) =
      ⟪J, spinDual (S j)⟫ • S j + (J.cross (S j)).cross (r3 j) := by
    rw [hPeq j, EuclideanSpace.cross_add_right, EuclideanSpace.cross_cross_left,
      inner_self_spinDual, zero_smul, sub_zero]
  have hterm2 : ((P j).cross (S j)).cross J =
      e3.cross J + (r2 j • e3.cross J - r1 j • (S j).cross J) +
        ((r3 j).cross (S j)).cross J := by
    rw [hPcross j, EuclideanSpace.cross_add_left, cross_sub_left,
      EuclideanSpace.cross_add_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_left]; abel
  have hterm3 : (lam / N) • ∑ k : Fin N, (S k).cross ((P k).cross (S k)) =
      -(lam • e3.cross J) + (lam / N) • ∑ k : Fin N, r2 k • (S k).cross e3 +
      (lam / N) • ∑ k : Fin N, (S k).cross ((r3 k).cross (S k)) := by
    have hk : ∀ k : Fin N, (S k).cross ((P k).cross (S k)) =
        -(e3.cross (S k)) + r2 k • (S k).cross e3 + (S k).cross ((r3 k).cross (S k)) := fun k ↦ by
      rw [hPcross k, EuclideanSpace.cross_add_right, cross_sub_right,
        EuclideanSpace.cross_add_right, EuclideanSpace.cross_smul_right,
        EuclideanSpace.cross_smul_right, EuclideanSpace.cross_self, smul_zero, sub_zero,
        EuclideanSpace.cross_anticomm e3 (S k)]
    simp_rw [hk, Finset.sum_add_distrib, smul_add]
    congr 2
    rw [Finset.sum_neg_distrib, smul_neg, sum_e3_cross, div_eq_mul_inv, mul_smul,
      ← EuclideanSpace.cross_smul_right]; rfl
  have hgradS_eq : spinHamiltonianGradS N ω lam (S, P) j =
      -(ω j) • S j + lam • (⟪J, spinDual (S j)⟫ • S j) +
      lam • (J.cross (S j)).cross (r3 j) + lam • ((r3 j).cross (S j)).cross J +
      (lam / N) • ∑ k : Fin N, (S k).cross ((r3 k).cross (S k)) +
      lam • (r2 j • e3.cross J - r1 j • (S j).cross J) +
      (lam / N) • ∑ k : Fin N, r2 k • (S k).cross e3 := by
    rw [spinHamiltonianGradS_apply, hterm1, hterm2, hterm3, smul_add, smul_add, smul_add]; abel
  have hdualP : spinDual (spinHamiltonianGradP N ω lam (S, P) j) =
      ω j • S j - ω j • (spinDual (r3 j) + r1 j • e3) -
      lam • (⟪J, spinDual (S j)⟫ • S j) -
      lam • ((r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
        (⟪J, spinDual (S j)⟫ * r1 j) • e3) := by
    rw [spinHamiltonianGradP_apply, hPeq j, smul_add, neg_smul, spinDual_def,
      EuclideanSpace.cross_add_left, EuclideanSpace.cross_add_left, cross_neg_left,
      EuclideanSpace.cross_smul_left, EuclideanSpace.cross_smul_left,
      EuclideanSpace.cross_smul_left]
    have hd1 : (spinDual (S j)).cross e3 = r1 j • e3 - S j := by
      rw [spinDual_def, EuclideanSpace.cross_anticomm e3 (S j), cross_neg_left,
        EuclideanSpace.cross_anticomm e3 (e3.cross (S j)), neg_neg, e3_cross_e3_cross, projE3_def]
    have hd2 : ((S j).cross (J.cross (S j))).cross e3 =
        -(⟪J, spinDual (S j)⟫ • S j) -
        ((r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
          (⟪J, spinDual (S j)⟫ * r1 j) • e3) := by
      rw [EuclideanSpace.cross_cross_right (S j) J (S j), EuclideanSpace.cross_anticomm e3 _,
        real_inner_self_eq_norm_sq, show ‖S j‖ ^ 2 = 1 + r2 j by simp [r2], add_smul, one_smul,
        cross_sub_right, EuclideanSpace.cross_add_right,
        EuclideanSpace.cross_smul_right, EuclideanSpace.cross_smul_right]
      have hid := cross_e3_residual_identity (S j) J
      have hcomb : e3.cross J - ⟪S j, J⟫ • e3.cross (S j) =
          ⟪J, spinDual (S j)⟫ • S j +
          ((-r2 j + r1 j ^ 2) • e3.cross J -
            (⟪e3, J⟫ * r1 j) • e3.cross (S j) - (⟪J, spinDual (S j)⟫ * r1 j) • e3) := by
        dsimp only [r1, r2]; rw [show -((‖S j‖ ^ 2 - 1)) + ⟪e3, S j⟫ ^ 2 =
          1 - ‖S j‖ ^ 2 + ⟪e3, S j⟫ ^ 2 by ring, ← hid]; abel
      rw [show e3.cross J + r2 j • e3.cross J - ⟪S j, J⟫ • e3.cross (S j) =
          (e3.cross J - ⟪S j, J⟫ • e3.cross (S j)) + r2 j • e3.cross J by abel, hcomb, add_smul,
        neg_smul]
      abel
    rw [hd1, hd2, ← spinDual_def]
    module
  rw [hgradS_eq, hdualP]; module

private theorem norm_spinDual_le (v : EuclideanSpace ℝ (Fin 3)) : ‖spinDual v‖ ≤ ‖v‖ := by
  simpa [spinDual_def, norm_e3] using norm_cross_le v e3

private theorem norm_e3_cross_le (v : EuclideanSpace ℝ (Fin 3)) : ‖e3.cross v‖ ≤ ‖v‖ := by
  simpa [norm_e3] using norm_cross_le e3 v

private theorem norm_momentum_constraint_deriv_le {N : ℕ} {ω : Fin N → ℝ} {lam M U : ℝ}
    {S P : SpinSpace N} (hM1 : 1 ≤ M) (hU0 : 0 ≤ U) (hωM : ∀ k, |ω k| ≤ M)
    (hS : ∀ k, ‖S k‖ ≤ M) (hJ : ‖spinMeanField N (WithLp.ofLp S)‖ ≤ M)
    (hr1 : ∀ k, |⟪e3, S k⟫| ≤ U) (hr2 : ∀ k, |‖S k‖ ^ 2 - 1| ≤ U)
    (hr3 : ∀ k, ‖P k - spinDual (S k)‖ ≤ U) (j : Fin N) :
    ‖-(spinHamiltonianGradS N ω lam (S, P) j) -
        spinDual (spinHamiltonianGradP N ω lam (S, P) j)‖ ≤
      (2 * M + 10 * |lam| * M ^ 2) * U := by
  set J := spinMeanField N (WithLp.ofLp S)
  set r1 : Fin N → ℝ := fun k ↦ ⟪e3, S k⟫
  set r2 : Fin N → ℝ := fun k ↦ ‖S k‖ ^ 2 - 1
  set r3 : Fin N → EuclideanSpace ℝ (Fin 3) := fun k ↦ P k - spinDual (S k)
  have hM0 : 0 ≤ M := by linarith
  have hMle2 : M ≤ M ^ 2 := by nlinarith
  have hSj := hS j
  rw [momentum_constraint_deriv_formula ω lam S P j]
  have ha1 : ‖ω j • (spinDual (r3 j) + r1 j • e3)‖ ≤ 2 * M * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖spinDual (r3 j) + r1 j • e3‖ ≤ 2 * U := by
      calc ‖spinDual (r3 j) + r1 j • e3‖ ≤ ‖spinDual (r3 j)‖ + ‖r1 j • e3‖ := norm_add_le _ _
        _ ≤ U + U := add_le_add ((norm_spinDual_le _).trans (hr3 j))
            (by rw [norm_smul, Real.norm_eq_abs, norm_e3, mul_one]; exact hr1 j)
        _ = 2 * U := by ring
    nlinarith [mul_le_mul (hωM j) h1 (norm_nonneg _) hM0]
  have ha2 : ‖lam • (J.cross (S j)).cross (r3 j)‖ ≤ |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖(J.cross (S j)).cross (r3 j)‖ ≤ M ^ 2 * U := by
      have h := (norm_cross_le _ _).trans (mul_le_mul (norm_cross_le J (S j)) (hr3 j)
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      nlinarith [mul_le_mul_of_nonneg_right
        (show ‖J‖ * ‖S j‖ ≤ M ^ 2 by nlinarith [norm_nonneg J, norm_nonneg (S j)]) hU0]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)]
  have ha3 : ‖lam • ((r3 j).cross (S j)).cross J‖ ≤ |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖((r3 j).cross (S j)).cross J‖ ≤ M ^ 2 * U := by
      have h := (norm_cross_le _ _).trans (mul_le_mul (norm_cross_le (r3 j) (S j)) hJ
        (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      have h2 := mul_le_mul (hr3 j) hSj (norm_nonneg _) hU0
      nlinarith [mul_le_mul_of_nonneg_right h2 hM0]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)]
  have ha4 : ‖(lam / N) • ∑ k : Fin N, (S k).cross ((r3 k).cross (S k))‖ ≤
      |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty, norm_zero,
        mul_zero]
      positivity
    · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hsum : ‖∑ k : Fin N, (S k).cross ((r3 k).cross (S k))‖ ≤ (N : ℝ) * (M ^ 2 * U) := by
        calc ‖∑ k : Fin N, (S k).cross ((r3 k).cross (S k))‖
            ≤ ∑ k : Fin N, ‖(S k).cross ((r3 k).cross (S k))‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, M ^ 2 * U := Finset.sum_le_sum fun k _ ↦ by
              have h1 := (norm_cross_le _ _).trans (mul_le_mul (hS k) (norm_cross_le (r3 k) (S k))
                (norm_nonneg _) hM0)
              have h2 := mul_le_mul (hr3 k) (hS k) (norm_nonneg _) hU0
              nlinarith [mul_le_mul_of_nonneg_left h2 hM0]
          _ = (N : ℝ) * (M ^ 2 * U) := by simp [nsmul_eq_mul]
      calc |lam| / (N : ℝ) * ‖∑ k : Fin N, (S k).cross ((r3 k).cross (S k))‖
          ≤ |lam| / (N : ℝ) * ((N : ℝ) * (M ^ 2 * U)) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg lam) hNposR.le)
        _ = |lam| * M ^ 2 * U := by field_simp [hNposR.ne']
  have ha5 : ‖lam • (r2 j • e3.cross J - r1 j • (S j).cross J)‖ ≤ 2 * |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖r2 j • e3.cross J - r1 j • (S j).cross J‖ ≤ 2 * M ^ 2 * U := by
      have ht1 : ‖r2 j • e3.cross J‖ ≤ U * M := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hr2 j) ((norm_e3_cross_le J).trans hJ) (norm_nonneg _) hU0
      have ht2 : ‖r1 j • (S j).cross J‖ ≤ U * M ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hr1 j) ((norm_cross_le (S j) J).trans
          (by nlinarith [norm_nonneg (S j), norm_nonneg J])) (norm_nonneg _) hU0
      nlinarith [norm_sub_le (r2 j • e3.cross J) (r1 j • (S j).cross J)]
    nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)]
  have ha6 : ‖(lam / N) • ∑ k : Fin N, r2 k • (S k).cross e3‖ ≤ |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp only [CharP.cast_eq_zero, div_zero, Finset.univ_eq_empty, Finset.sum_empty, norm_zero,
        mul_zero]
      positivity
    · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
      have hsum : ‖∑ k : Fin N, r2 k • (S k).cross e3‖ ≤ (N : ℝ) * (M ^ 2 * U) := by
        calc ‖∑ k : Fin N, r2 k • (S k).cross e3‖
            ≤ ∑ k : Fin N, ‖r2 k • (S k).cross e3‖ := norm_sum_le _ _
          _ ≤ ∑ _k : Fin N, M ^ 2 * U := Finset.sum_le_sum fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, ← spinDual_def]
              have h := mul_le_mul (hr2 k) ((norm_spinDual_le _).trans (hS k)) (norm_nonneg _) hU0
              nlinarith
          _ = (N : ℝ) * (M ^ 2 * U) := by simp [nsmul_eq_mul]
      calc |lam| / (N : ℝ) * ‖∑ k : Fin N, r2 k • (S k).cross e3‖
          ≤ |lam| / (N : ℝ) * ((N : ℝ) * (M ^ 2 * U)) :=
            mul_le_mul_of_nonneg_left hsum (div_nonneg (abs_nonneg lam) hNposR.le)
        _ = |lam| * M ^ 2 * U := by field_simp [hNposR.ne']
  have ha7 : ‖lam • ((r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
      (⟪J, spinDual (S j)⟫ * r1 j) • e3)‖ ≤ 3 * |lam| * M ^ 2 * U := by
    rw [norm_smul, Real.norm_eq_abs]
    have hr1_M : |r1 j| ≤ M :=
      (abs_real_inner_le_norm e3 (S j)).trans (by simpa [norm_e3] using hSj)
    have h1 : ‖(r1 j ^ 2) • e3.cross J‖ ≤ M ^ 2 * U := by
      rw [norm_smul, Real.norm_eq_abs, sq, abs_mul]
      have hsq : |r1 j| * |r1 j| ≤ M * U := mul_le_mul hr1_M (hr1 j) (abs_nonneg _) hM0
      nlinarith [mul_le_mul hsq ((norm_e3_cross_le J).trans hJ) (norm_nonneg _) (by positivity)]
    have h2 : ‖(⟪e3, J⟫ * r1 j) • e3.cross (S j)‖ ≤ M ^ 2 * U := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hJ3 : |⟪e3, J⟫| ≤ M :=
        (abs_real_inner_le_norm e3 J).trans (by simpa [norm_e3] using hJ)
      have hc := mul_le_mul hJ3 (hr1 j) (abs_nonneg _) hM0
      nlinarith [mul_le_mul hc ((norm_e3_cross_le (S j)).trans hSj) (norm_nonneg _) (by positivity)]
    have h3 : ‖(⟪J, spinDual (S j)⟫ * r1 j) • e3‖ ≤ M ^ 2 * U := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, norm_e3, mul_one]
      have hJd : |⟪J, spinDual (S j)⟫| ≤ M ^ 2 :=
        (abs_real_inner_le_norm J (spinDual (S j))).trans
          (by nlinarith [norm_spinDual_le (S j), norm_nonneg J, norm_nonneg (spinDual (S j))])
      exact mul_le_mul hJd (hr1 j) (abs_nonneg _) (sq_nonneg M)
    have htot : ‖(r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
        (⟪J, spinDual (S j)⟫ * r1 j) • e3‖ ≤ 3 * M ^ 2 * U := by
      calc ‖(r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j) -
              (⟪J, spinDual (S j)⟫ * r1 j) • e3‖
          ≤ ‖(r1 j ^ 2) • e3.cross J - (⟪e3, J⟫ * r1 j) • e3.cross (S j)‖ +
              ‖(⟪J, spinDual (S j)⟫ * r1 j) • e3‖ := norm_sub_le _ _
        _ ≤ (‖(r1 j ^ 2) • e3.cross J‖ + ‖(⟪e3, J⟫ * r1 j) • e3.cross (S j)‖) +
              ‖(⟪J, spinDual (S j)⟫ * r1 j) • e3‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ 3 * M ^ 2 * U := by linarith
    nlinarith [mul_le_mul_of_nonneg_left htot (abs_nonneg lam)]
  have hall := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add
          ((norm_sub_le _ _).trans (add_le_add
            ((norm_sub_le _ _).trans (add_le_add ha1 ha2)) ha3)) ha4)) ha5)) ha6)) ha7)
  dsimp only [J, r1, r2, r3] at hall ⊢
  have hnonneg : 0 ≤ |lam| * M ^ 2 * U := by positivity
  linarith

/-- Converse and global submanifold-invariance direction of Theorem 7 (`Thm_Hamiltonian`,
`L850`–`L940`): any solution of Hamilton's equations for `spinHamiltonian` on `ℝ` starting from
planar unit Kuramoto initial conditions (`S_j(0) ⊥ e₃`, `‖S_j(0)‖ = 1`, `P_j(0) = S_j(0) × e₃`)
remains on the planar Kuramoto submanifold for all `t ∈ ℝ`, solves `IsSpinSolution`, and has
constant energy `E = -∑_j ω_j`. -/
theorem isSpinSolution_of_isSpinHamiltonianSolution_planar_unit {N : ℕ} {ω : Fin N → ℝ} {lam : ℝ}
    {γ : ℝ → SpinPhase N} (hγ : IsSpinHamiltonianSolution N ω lam γ)
    (hcopl0 : ∀ j : Fin N, ⟪e3, (γ 0).1 j⟫ = 0)
    (hunit0 : ∀ j : Fin N, ‖(γ 0).1 j‖ = 1)
    (hP0 : ∀ j : Fin N, (γ 0).2 j = spinDual ((γ 0).1 j)) :
    (∀ t (j : Fin N), ⟪e3, (γ t).1 j⟫ = 0 ∧ ‖(γ t).1 j‖ = 1 ∧
        (γ t).2 j = spinDual ((γ t).1 j)) ∧
    IsSpinSolution N ω lam (fun t j ↦ (γ t).1 j) ∧
    ∀ t : ℝ, spinHamiltonian N ω lam (γ t) = -∑ j : Fin N, ω j := by
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ s).continuousAt
  have hR_zero : ∀ t : ℝ, planarConstraintOf N (γ t) = 0 := fun t ↦ by
    set T : ℝ := |t| + 1
    obtain ⟨B, hB⟩ := (isCompact_Icc.image hγ_cont).isBounded.subset_closedBall (0 : SpinPhase N)
    let M : ℝ := max (max B 1) (∑ k : Fin N, |ω k|)
    have hM1 : 1 ≤ M := le_trans (le_max_right B 1) (le_max_left _ _)
    have hM0 : 0 ≤ M := by linarith
    have hBM : B ≤ M := le_trans (le_max_left B 1) (le_max_left _ _)
    have hωM : ∀ k : Fin N, |ω k| ≤ M := fun k ↦
      le_trans (Finset.single_le_sum (fun m _ ↦ abs_nonneg (ω m)) (Finset.mem_univ k))
        (le_max_right _ _)
    have hS_bd : ∀ s ∈ Set.Icc (-T) T, ∀ k : Fin N, ‖(γ s).1 k‖ ≤ M := fun s hs k ↦ by
      have hmem : γ s ∈ Metric.closedBall (0 : SpinPhase N) B := hB ⟨s, hs, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      exact (PiLp.norm_apply_le (γ s).1 k).trans ((le_max_left _ _).trans (hmem.trans hBM))
    have hJ_bd : ∀ s ∈ Set.Icc (-T) T, ‖spinMeanField N (WithLp.ofLp (γ s).1)‖ ≤ M := fun s hs ↦ by
      rw [spinMeanField_def, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simpa using hM0
      · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
        have hsum : ‖∑ k : Fin N, (γ s).1 k‖ ≤ (N : ℝ) * M := by
          calc ‖∑ k : Fin N, (γ s).1 k‖ ≤ ∑ k : Fin N, ‖(γ s).1 k‖ := norm_sum_le _ _
            _ ≤ ∑ _k : Fin N, M := Finset.sum_le_sum fun k _ ↦ hS_bd s hs k
            _ = (N : ℝ) * M := by simp [nsmul_eq_mul]
        have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNposR.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul] at hmul
    let u : ℝ → PlanarConstraint N := fun s ↦ planarConstraintOf N (γ s)
    let u' : ℝ → PlanarConstraint N := fun s ↦
      (fun j ↦ ⟪e3, spinHamiltonianGradP N ω lam (γ s) j⟫,
       fun j ↦ 2 * ⟪(γ s).1 j, spinHamiltonianGradP N ω lam (γ s) j⟫,
       fun j ↦ -(spinHamiltonianGradS N ω lam (γ s) j) -
         spinDual (spinHamiltonianGradP N ω lam (γ s) j))
    have hu_deriv : ∀ s : ℝ, HasDerivAt u (u' s) s := fun s ↦ by
      have ⟨h1, h2⟩ := (isSpinHamiltonianSolution_iff N ω lam γ).mp hγ s
      have hSj : ∀ j : Fin N, HasDerivAt (fun r ↦ (γ r).1 j)
          (spinHamiltonianGradP N ω lam (γ s) j) s := fun j ↦ by
        change HasDerivAt (⇑(projSpinCLM N j) ∘ fun r ↦ (γ r).1) _ s
        exact (projSpinCLM N j).hasFDerivAt.comp_hasDerivAt s h1
      have hPj : ∀ j : Fin N, HasDerivAt (fun r ↦ (γ r).2 j)
          (-(spinHamiltonianGradS N ω lam (γ s) j)) s := fun j ↦ by
        change HasDerivAt (⇑(projSpinCLM N j) ∘ fun r ↦ (γ r).2) _ s
        exact (projSpinCLM N j).hasFDerivAt.comp_hasDerivAt s h2
      have hd1 : HasDerivAt (fun r ↦ (u r).1) (u' s).1 s := hasDerivAt_pi.mpr fun j ↦ by
        simpa [u, u', planarConstraintOf] using (hasDerivAt_const s e3).inner ℝ (hSj j)
      have hd2 : HasDerivAt (fun r ↦ (u r).2.1) (u' s).2.1 s := hasDerivAt_pi.mpr fun j ↦ by
        have hsq := ((hSj j).inner ℝ (hSj j)).sub_const (1 : ℝ)
        convert hsq using 1
        · funext r; simp [u, planarConstraintOf]
        · dsimp only [u']; rw [real_inner_comm]; ring
      have hd3 : HasDerivAt (fun r ↦ (u r).2.2) (u' s).2.2 s := hasDerivAt_pi.mpr fun j ↦ by
        have hd_dual : HasDerivAt (fun r ↦ spinDual ((γ r).1 j))
            (spinDual (spinHamiltonianGradP N ω lam (γ s) j)) s := by
          change HasDerivAt (⇑(crossBL.flip e3) ∘ fun r ↦ (γ r).1 j) _ s
          exact (crossBL.flip e3).hasFDerivAt.comp_hasDerivAt s (hSj j)
        exact (hPj j).sub hd_dual
      exact hd1.prodMk (hd2.prodMk hd3)
    let K : ℝ := 2 * M ^ 2 + 10 * |lam| * M ^ 2 + 2 * M
    have hK0 : 0 ≤ K := by positivity
    have hu_bound : ∀ s ∈ Set.Icc (-T) T, ‖u' s‖ ≤ K * ‖u s‖ := fun s hs ↦ by
      set S := (γ s).1; set P := (γ s).2; set J := spinMeanField N (WithLp.ofLp S); set U := ‖u s‖
      have hU0 : 0 ≤ U := norm_nonneg _
      have hr1_le : ∀ k : Fin N, |⟪e3, S k⟫| ≤ U := fun k ↦
        (Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm (u s).1 k).trans (le_max_left _ _))
      have hr2_le : ∀ k : Fin N, |‖S k‖ ^ 2 - 1| ≤ U := fun k ↦
        (Real.norm_eq_abs _).symm.le.trans
          ((norm_le_pi_norm (u s).2.1 k).trans ((le_max_left _ _).trans (le_max_right _ _)))
      have hr3_le : ∀ k : Fin N, ‖P k - spinDual (S k)‖ ≤ U := fun k ↦
        (norm_le_pi_norm (u s).2.2 k).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hmean_r1 : |⟪e3, J⟫| ≤ U := by
        rw [show J = spinMeanField N (WithLp.ofLp S) from rfl, spinMeanField_def,
          inner_smul_right, inner_sum, abs_mul, abs_inv, Nat.abs_cast]
        rcases Nat.eq_zero_or_pos N with rfl | hNpos
        · simpa using hU0
        · have hNposR : (0 : ℝ) < N := by exact_mod_cast hNpos
          have h1 : |∑ k : Fin N, ⟪e3, S k⟫| ≤ (N : ℝ) * U := by
            calc |∑ k : Fin N, ⟪e3, S k⟫| ≤ ∑ k : Fin N, |⟪e3, S k⟫| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin N, U := Finset.sum_le_sum fun k _ ↦ hr1_le k
              _ = (N : ℝ) * U := by simp [nsmul_eq_mul]
          have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hNposR.le)
          rwa [← mul_assoc, inv_mul_cancel₀ hNposR.ne', one_mul] at h2
      have hgradP_decomp : ∀ j : Fin N, spinHamiltonianGradP N ω lam (S, P) j =
          spinRHS N ω lam (WithLp.ofLp S) j - ω j • (P j - spinDual (S j)) := fun j ↦ by
        rw [spinHamiltonianGradP_apply, spinRHS_def, spinDual_def,
          EuclideanSpace.cross_anticomm e3 (S j)]; module
      have hb1 : ‖(u' s).1‖ ≤ K * U := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 hU0)]; intro j
        rw [Real.norm_eq_abs]; dsimp only [u']
        rw [hgradP_decomp j, inner_sub_right, inner_smul_right, inner_e3_spinRHS]
        have hSj := hS_bd s hs j; have hJb := hJ_bd s hs
        have hSJ : |⟪S j, J⟫| ≤ M ^ 2 :=
          (abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (S j)])
        have he3r3 : |⟪e3, P j - spinDual (S j)⟫| ≤ U :=
          (abs_real_inner_le_norm _ _).trans (by simpa [norm_e3] using hr3_le j)
        have ht1 : |lam * (‖S j‖ ^ 2 * ⟪e3, J⟫ - ⟪S j, J⟫ * ⟪e3, S j⟫)| ≤
            2 * |lam| * M ^ 2 * U := by
          rw [abs_mul]
          have hsub : |‖S j‖ ^ 2 * ⟪e3, J⟫ - ⟪S j, J⟫ * ⟪e3, S j⟫| ≤ 2 * M ^ 2 * U := by
            have h := abs_sub (‖S j‖ ^ 2 * ⟪e3, J⟫) (⟪S j, J⟫ * ⟪e3, S j⟫)
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖S j‖)] at h
            have hSq : ‖S j‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (S j)]
            nlinarith [mul_le_mul hSq hmean_r1 (abs_nonneg _) (sq_nonneg M),
              mul_le_mul hSJ (hr1_le j) (abs_nonneg _) (sq_nonneg M)]
          nlinarith [mul_le_mul_of_nonneg_left hsub (abs_nonneg lam)]
        have ht2 : |ω j * ⟪e3, P j - spinDual (S j)⟫| ≤ M * U := by
          rw [abs_mul]; exact mul_le_mul (hωM j) he3r3 (abs_nonneg _) hM0
        have htri := abs_sub (lam * (‖S j‖ ^ 2 * ⟪e3, J⟫ - ⟪S j, J⟫ * ⟪e3, S j⟫))
          (ω j * ⟪e3, P j - spinDual (S j)⟫)
        have hKge : 2 * |lam| * M ^ 2 + M ≤ K := by
          dsimp only [K]; nlinarith [sq_nonneg M, abs_nonneg lam]
        nlinarith [mul_le_mul_of_nonneg_right hKge hU0]
      have hb2 : ‖(u' s).2.1‖ ≤ K * U := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 hU0)]; intro j
        rw [Real.norm_eq_abs]; dsimp only [u']
        rw [hgradP_decomp j, inner_sub_right, spinRHS_perp, zero_sub, inner_smul_right,
          mul_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hSr3 : |⟪S j, P j - spinDual (S j)⟫| ≤ M * U :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hS_bd s hs j) (hr3_le j) (norm_nonneg _) hM0)
        have hprod : 2 * (|ω j| * |⟪S j, P j - spinDual (S j)⟫|) ≤ 2 * M ^ 2 * U := by
          nlinarith [mul_le_mul (hωM j) hSr3 (abs_nonneg _) hM0]
        have hKge : 2 * M ^ 2 ≤ K := by dsimp only [K]; nlinarith [sq_nonneg M, abs_nonneg lam]
        nlinarith [mul_le_mul_of_nonneg_right hKge hU0]
      have hb3 : ‖(u' s).2.2‖ ≤ K * U := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK0 hU0)]; intro j
        have h := norm_momentum_constraint_deriv_le (ω := ω) (lam := lam) hM1 hU0 hωM
          (hS_bd s hs) (hJ_bd s hs) hr1_le hr2_le hr3_le j
        have hKge : 2 * M + 10 * |lam| * M ^ 2 ≤ K := by dsimp only [K]; nlinarith [sq_nonneg M]
        exact h.trans (mul_le_mul_of_nonneg_right hKge hU0)
      change max ‖(u' s).1‖ (max ‖(u' s).2.1‖ ‖(u' s).2.2‖) ≤ K * U
      exact max_le hb1 (max_le hb2 hb3)
    have hu0 : u 0 = 0 := by
      refine Prod.ext (funext hcopl0) (Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_))
      · simp [u, planarConstraintOf, hunit0 j]
      · simp [u, planarConstraintOf, hP0 j]
    have hT0 : 0 ≤ T := by positivity
    rcases le_total 0 t with ht | ht
    · exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun s _ ↦ (hu_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hu_deriv s).hasDerivWithinAt) hu0
        (fun s hs ↦ hu_bound s ⟨by linarith [hs.1, hT0], by linarith [hs.2, abs_of_nonneg ht]⟩)
        t ⟨ht, le_rfl⟩
    · let g : ℝ → PlanarConstraint N := fun s ↦ u (-s)
      let g' : ℝ → PlanarConstraint N := fun s ↦ -(u' (-s))
      have hg : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦ by
        have hcomp : HasDerivAt (u ∘ Neg.neg) ((-1 : ℝ) • u' (-s)) s :=
          (hu_deriv (-s)).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at hcomp
        exact hcomp
      have hg0 : g (-t) = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hg s).hasDerivWithinAt) (by simpa [g] using hu0)
        (fun s hs ↦ by
          have hs_mem : -s ∈ Set.Icc (-T) T :=
            ⟨by linarith [hs.2, neg_le_abs t], by linarith [hs.1, hT0]⟩
          simpa [g, g', norm_neg] using hu_bound (-s) hs_mem)
        (-t) ⟨neg_nonneg.mpr ht, le_rfl⟩
      simpa [g] using hg0
  have hinv : ∀ t (j : Fin N),
      ⟪e3, (γ t).1 j⟫ = 0 ∧ ‖(γ t).1 j‖ = 1 ∧ (γ t).2 j = spinDual ((γ t).1 j) := fun t j ↦ by
    have h0 := hR_zero t
    have h1 : ⟪e3, (γ t).1 j⟫ = 0 := congr_fun (congr_arg Prod.fst h0) j
    have h2 : ‖(γ t).1 j‖ ^ 2 - 1 = 0 := congr_fun (congr_arg (fun p ↦ p.2.1) h0) j
    have h3 : (γ t).2 j - spinDual ((γ t).1 j) = 0 := congr_fun (congr_arg (fun p ↦ p.2.2) h0) j
    exact ⟨h1, by nlinarith [norm_nonneg ((γ t).1 j)], sub_eq_zero.mp h3⟩
  have hsol : IsSpinSolution N ω lam (fun t j ↦ (γ t).1 j) := fun t j ↦ by
    have h1 := ((isSpinHamiltonianSolution_iff N ω lam γ).mp hγ t).1
    have hcoord : HasDerivAt (fun s ↦ (γ s).1 j) (spinHamiltonianGradP N ω lam (γ t) j) t := by
      change HasDerivAt (⇑(projSpinCLM N j) ∘ fun s ↦ (γ s).1) _ t
      exact (projSpinCLM N j).hasFDerivAt.comp_hasDerivAt t h1
    rw [spinHamiltonianGradP_eq_spinRHS_of_dual (fun k ↦ (hinv t k).2.2) j] at hcoord
    exact hcoord
  refine ⟨hinv, hsol, fun t ↦ ?_⟩
  exact spinHamiltonian_planar_unit_eq_energy (fun k ↦ (hinv t k).1)
    (fun k ↦ (hinv t k).2.1) (fun k ↦ (hinv t k).2.2)

/-- Concrete non-degenerate counterexample to the intermediate gradient formula in `L888` of the
proof of `Thm_Hamiltonian`: at `N = 2`, `ω = ![0, 1]`, `λ = 1`, `S = ![e₁, e₂]`, `P = S × e₃`,
the exact Fréchet gradient `∇_{S₀} H` differs from the `L888` formula
`-ω₀ S₀ + λ (J × S₀) × P₀ + λ (P₀ × S₀) × J - (λ / N) ∑_{k ≠ 0} S_k × (P_k × S_k)`. -/
theorem erratum_thm7_gradS_L888_counterexample :
    let ω : Fin 2 → ℝ := ![0, 1]
    let S : SpinSpace 2 := WithLp.toLp 2 ![planarSpin 0, planarSpin (Real.pi / 2)]
    let P : SpinSpace 2 := WithLp.toLp 2 fun j ↦ spinDual (S j)
    let J := spinMeanField 2 (WithLp.ofLp S)
    let paperGradS0 : EuclideanSpace ℝ (Fin 3) :=
      -(ω 0) • S 0 + (1 : ℝ) • (J.cross (S 0)).cross (P 0) +
        (1 : ℝ) • ((P 0).cross (S 0)).cross J -
        ((1 : ℝ) / 2) • ((S 1).cross ((P 1).cross (S 1)))
    spinHamiltonianGradS 2 ω 1 (S, P) 0 ≠ paperGradS0 := by
  intro ω S P J paperGradS0 heq
  have hcopl : ∀ k : Fin 2, ⟪e3, S k⟫ = 0 := fun k ↦ by fin_cases k <;> simp [S]
  have hunit : ∀ k : Fin 2, ‖S k‖ = 1 := fun k ↦ by fin_cases k <;> simp [S]
  have hdiff : spinHamiltonianGradS 2 ω 1 (S, P) 0 - paperGradS0 =
      ((1 : ℝ) / 2) • (S 0).cross e3 + (S 1).cross e3 := by
    have hP0 : (P 0).cross (S 0) = e3 := by
      rw [show P 0 = spinDual (S 0) from rfl, spinDual_cross_self_of_perp (hcopl 0), hunit 0,
        one_pow, one_smul]
    have hP1 : (P 1).cross (S 1) = e3 := by
      rw [show P 1 = spinDual (S 1) from rfl, spinDual_cross_self_of_perp (hcopl 1), hunit 1,
        one_pow, one_smul]
    rw [spinHamiltonianGradS_apply, Fin.sum_univ_two, hP0, hP1]
    dsimp only [paperGradS0]
    rw [hP0, hP1, smul_add]
    simp only [Nat.cast_ofNat]
    module
  rw [heq, sub_self] at hdiff
  have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hdiff.symm
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, cross_e3, S,
    Matrix.cons_val_zero, Matrix.cons_val_one, planarSpin_apply_one, Real.sin_zero,
    Real.sin_pi_div_two] at h0
  norm_num at h0

/-- Intended-domain non-vacuity witness for Theorem 7: the rotating two-oscillator planar unit-spin
Kuramoto solution with `ω = ![1, 3 / 2]`, `λ = 1`, and constant phase lag `π / 6` yields a
non-trivial solution of Hamilton's equations for `spinHamiltonian` with energy `-5 / 2`. -/
theorem nonvacuity_rotating_two_spin_hamiltonian :
    let ω : Fin 2 → ℝ := ![1, 3 / 2]
    let θ : ℝ → Fin 2 → ℝ := fun t ↦ ![(5 / 4 : ℝ) * t, (5 / 4 : ℝ) * t + Real.pi / 6]
    let γ : ℝ → SpinPhase 2 := fun t ↦
      (WithLp.toLp 2 fun j ↦ planarSpin (θ t j),
       WithLp.toLp 2 fun j ↦ spinDual (planarSpin (θ t j)))
    ω 0 ≠ ω 1 ∧
    IsSpinHamiltonianSolution 2 ω 1 γ ∧
    ∀ t : ℝ, spinHamiltonian 2 ω 1 (γ t) = -(5 / 2 : ℝ) := by
  intro ω θ γ
  have ⟨hωne, _, hpl, hsol, _⟩ := nonvacuity_rotating_two_spin_stationary
  have ⟨hHam, hE⟩ := isSpinHamiltonianSolution_of_isSpinSolution_planar_unit hsol
    (fun j ↦ (hpl 0 j).1) (fun j ↦ (hpl 0 j).2)
  refine ⟨hωne, hHam, fun t ↦ ?_⟩
  rw [hE t, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end HamiltonEquationsAndTheorem7

end Papers.arxiv_2601_00113
