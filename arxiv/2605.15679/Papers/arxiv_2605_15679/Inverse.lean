module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mattia Scomparin, "Spectral separation of
   variables from equivalent Lagrangian systems", arXiv:2605.15679 (v1),
   https://arxiv.org/abs/2605.15679v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_15679.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Inverse Characterization of Separable Systems with Non-Symmetric Kinetic Matrices

This module formalizes Section 5 of Mattia Scomparin, *Spectral separation of variables from
equivalent Lagrangian systems* (`arXiv:2605.15679v1`), characterizing when a constant-matrix
second-order system `A q̈ + ∇Ũ(q) = 0` (with invertible, not necessarily symmetric `A`) is
dynamically equivalent to a completely separated canonical system `q̈_i + f_i'(q_i) = 0`.

## Main declarations

* `separatedPotential`: additive univariate potential `∑ i, f i (q_i)`.
* `NonSymmCompatCond`: first-order compatibility condition
  `∂_{q_i} Ũ(q) = ∑ j, A_{ij} f_j'(q_j)`.
* `HasOffDiagColEntry`: non-degeneracy hypothesis requiring every column of `A` to have a nonzero
  off-diagonal entry.
* `inverseQuadraticPotential`: quadratic potential
  `∑ i, ∑ j, (α_j A_{ij} q_i q_j + β_j A_{ij} q_i) + C`.
* `sameEulerLagrangeEqs_separated_iff`, `isQuadraticEL_iff_separated_of_nonSymmCompatCond`:
  inverse equivalence for an invertible non-symmetric kinetic matrix.
* `IsGeneralELAt`, `isGeneralEL_quadraticLagrangian_iff_separated`,
  `isGeneralELAt_quadraticLagrangian_iff_separated_iff`: repaired variational Euler--Lagrange
  equivalence using the symmetrized kinetic matrix `(1/2) • (A + Aᵀ)`.
* `offDiag_second_deriv_eq_of_nonSymmCompatCond`: mixed-partial integrability identity
  `A_{ik} f_k''(t) = A_{ki} f_i''(s)` for `i ≠ k`.
* `inverseQuadraticPotential_satisfies_condE`: sufficiency half of the quadratic potential
  characterization (valid for every matrix `A`).
* `inverse_potential_characterization`: necessity and uniqueness under `HasOffDiagColEntry A`,
  establishing `A_{ij} α_j = A_{ji} α_i`, `f_i'(x) = 2 α_i x + β_i`, and
  `Ũ = inverseQuadraticPotential A α β C`.
* `nonSymmExampleMatrix`, `nonSymmExample_joint_witness`: concrete non-symmetric `2 × 2` witness
  jointly satisfying all hypotheses of `inverse_potential_characterization`.

## Source correspondence

* Section 5 (`sec:inv`), Equations `eq:Lagasym`, `eq:condE`, `eq:aaa`, `eq:potentialU`, and
  Propositions 5.1--5.2.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2605_15679/Errata.lean`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_15679

open Matrix

/-! ### Separated potentials and compatibility conditions -/

section Definitions

variable {n : ℕ}

/-- The separated potential `∑ i, f i (q_i)` built from univariate coordinate potentials `f`. -/
def separatedPotential (f : Fin n → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, f i (q.ofLp i)

/-- Definitional unfolding of `separatedPotential`. -/
theorem separatedPotential_def (f : Fin n → ℝ → ℝ) :
    separatedPotential f = fun q ↦ ∑ i : Fin n, f i (q.ofLp i) := by rfl

@[simp]
theorem separatedPotential_apply (f : Fin n → ℝ → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    separatedPotential f q = ∑ i : Fin n, f i (q.ofLp i) := by rfl

/-- First-order compatibility condition `∂_{q_i} Ũ(q) = ∑ j, A_{ij} f_j'(q_j)` relating the
gradient of `Ũ` to the separated forces `f_j'` through the kinetic matrix `A`. -/
noncomputable def NonSymmCompatCond (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → ℝ → ℝ) : Prop :=
  ∀ (q : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    partialDeriv Utilde i q = ∑ j : Fin n, A i j * deriv (f j) (q.ofLp j)

/-- Definitional unfolding of `NonSymmCompatCond`. -/
theorem nonSymmCompatCond_def (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → ℝ → ℝ) :
    NonSymmCompatCond A Utilde f =
      (∀ (q : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        partialDeriv Utilde i q = ∑ j : Fin n, A i j * deriv (f j) (q.ofLp j)) := by rfl

@[simp]
theorem nonSymmCompatCond_iff (A : Matrix (Fin n) (Fin n) ℝ)
    (Utilde : EuclideanSpace ℝ (Fin n) → ℝ) (f : Fin n → ℝ → ℝ) :
    NonSymmCompatCond A Utilde f ↔
      ∀ (q : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        partialDeriv Utilde i q = ∑ j : Fin n, A i j * deriv (f j) (q.ofLp j) := by exact Iff.rfl

/-- Every column `i` of `A` contains a nonzero off-diagonal entry `A k i ≠ 0` (`k ≠ i`). This is
the sharp condition ensuring that the mixed-partial identities `A_{ik} f_k''(t) = A_{ki} f_i''(s)`
force every `f_i''` to be constant. -/
def HasOffDiagColEntry (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ A k i ≠ 0

/-- Definitional unfolding of `HasOffDiagColEntry`. -/
theorem hasOffDiagColEntry_def (A : Matrix (Fin n) (Fin n) ℝ) :
    HasOffDiagColEntry A = (∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ A k i ≠ 0) := by rfl

@[simp]
theorem hasOffDiagColEntry_iff (A : Matrix (Fin n) (Fin n) ℝ) :
    HasOffDiagColEntry A ↔ ∀ i : Fin n, ∃ k : Fin n, k ≠ i ∧ A k i ≠ 0 := by exact Iff.rfl

/-- The quadratic potential `∑ i, ∑ j, (α_j A_{ij} q_i q_j + β_j A_{ij} q_i) + C` arising in
the inverse characterization of separable non-symmetric quadratic systems. -/
def inverseQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (C : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (α j * A i j * q.ofLp i * q.ofLp j + β j * A i j * q.ofLp i) + C

/-- Definitional unfolding of `inverseQuadraticPotential`. -/
theorem inverseQuadraticPotential_def (A : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (C : ℝ) :
    inverseQuadraticPotential A α β C = fun q ↦ ∑ i : Fin n, ∑ j : Fin n,
      (α j * A i j * q.ofLp i * q.ofLp j + β j * A i j * q.ofLp i) + C := by rfl

@[simp]
theorem inverseQuadraticPotential_apply (A : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ) (C : ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    inverseQuadraticPotential A α β C q = ∑ i : Fin n, ∑ j : Fin n,
      (α j * A i j * q.ofLp i * q.ofLp j + β j * A i j * q.ofLp i) + C := by rfl

private lemma contDiff_coord (m : WithTop ℕ∞) (i : Fin n) :
    ContDiff ℝ m (fun q : EuclideanSpace ℝ (Fin n) ↦ q.ofLp i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma hasFDerivAt_coord (i : Fin n) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) q :=
  (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

/-- Regularity of `separatedPotential f` inherited from its univariate summands. -/
theorem contDiff_separatedPotential {m : WithTop ℕ∞} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ m (f i)) :
    ContDiff ℝ m (separatedPotential f) := by
  rw [separatedPotential_def]
  exact ContDiff.sum fun i _ ↦ (hf i).comp (contDiff_coord m i)

/-- Fréchet derivative of `separatedPotential f` at a point where each `f j` is differentiable. -/
theorem hasFDerivAt_separatedPotential {f : Fin n → ℝ → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ j, DifferentiableAt ℝ (f j) (q.ofLp j)) :
    HasFDerivAt (separatedPotential f)
      (∑ j : Fin n, (deriv (f j) (q.ofLp j)) •
        (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) q := by
  rw [separatedPotential_def]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  refine ((hf j).hasDerivAt.hasFDerivAt.comp q (hasFDerivAt_coord j q)).congr_fderiv ?_
  ext v; simp [mul_comm]

/-- Differentiability of `separatedPotential f` inherited from its univariate summands. -/
theorem differentiable_separatedPotential {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) :
    Differentiable ℝ (separatedPotential f) := fun q ↦
  (hasFDerivAt_separatedPotential (fun j ↦ hf j (q.ofLp j))).differentiableAt

/-- The `i`-th partial derivative of `separatedPotential f` equals `deriv (f i) (q_i)`. -/
theorem partialDeriv_separatedPotential {f : Fin n → ℝ → ℝ} {q : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ j, DifferentiableAt ℝ (f j) (q.ofLp j)) (i : Fin n) :
    partialDeriv (separatedPotential f) i q = deriv (f i) (q.ofLp i) := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_separatedPotential hf).fderiv]
  simp [PiLp.single_apply]

/-- The quadratic potential `inverseQuadraticPotential A α β C` is smooth of any order `m`. -/
theorem contDiff_inverseQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ) (α β : Fin n → ℝ)
    (C : ℝ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (inverseQuadraticPotential A α β C) := by
  rw [inverseQuadraticPotential_def]
  refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add contDiff_const
  exact ((contDiff_const.mul (contDiff_coord m i)).mul (contDiff_coord m j)).add
    (contDiff_const.mul (contDiff_coord m i))

end Definitions

/-! ### Inverse equivalence for a non-symmetric kinetic matrix -/

section InverseEquivalence

variable {n : ℕ}

private lemma mulVec_eq_zero_iff_of_isUnit_det {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    (v : Fin n → ℝ) :
    A *ᵥ v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by rw [hv, Matrix.mulVec_zero]⟩
  calc
    v = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hA]
    _ = A⁻¹ *ᵥ (A *ᵥ v) := (Matrix.mulVec_mulVec v A⁻¹ A).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- For an invertible (not necessarily symmetric) matrix `A` and differentiable univariate
potentials `f`, the separated canonical system `q̈_i + f_i'(q_i) = 0` has the same Euler--Lagrange
equations as `A q̈ + ∇Ũ(q) = 0` if and only if `NonSymmCompatCond A Utilde f` holds. -/
theorem sameEulerLagrangeEqs_separated_iff {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A.det)
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) :
    SameEulerLagrangeEqs A (separatedPotential f) Utilde ↔ NonSymmCompatCond A Utilde f := by
  rw [sameEulerLagrangeEqs_iff, nonSymmCompatCond_iff]
  constructor
  · intro hsame q i
    let a : EuclideanSpace ℝ (Fin n) := -(gradient (separatedPotential f) q)
    have hL : a.ofLp + (gradient (separatedPotential f) q).ofLp = 0 := by ext j; simp [a]
    have hi := congrFun ((hsame q a).mp hL) i
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct] at hi
    have ha : ∀ j, a.ofLp j = -(deriv (f j) (q.ofLp j)) := fun j ↦ by
      have hgrad : (gradient (separatedPotential f) q).ofLp j = deriv (f j) (q.ofLp j) := by
        rw [← partialDeriv_apply, partialDeriv_separatedPotential (fun k ↦ hf k (q.ofLp k)) j]
      simp [a, hgrad]
    rw [partialDeriv_apply]
    have hsum :
        ∑ j : Fin n, A i j * a.ofLp j = -(∑ j : Fin n, A i j * deriv (f j) (q.ofLp j)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [ha j]; ring
    linarith
  · intro hcompat q a
    have hgrad_eq : (gradient Utilde q).ofLp = A *ᵥ (gradient (separatedPotential f) q).ofLp := by
      ext i; rw [← partialDeriv_apply, hcompat q i]; simp only [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← partialDeriv_apply, partialDeriv_separatedPotential (fun k ↦ hf k (q.ofLp k)) j]
    rw [hgrad_eq, ← Matrix.mulVec_add, mulVec_eq_zero_iff_of_isUnit_det hA]

/-- Under `IsUnit A.det`, `∀ i, Differentiable ℝ (f i)`, and `NonSymmCompatCond A Utilde f`, a
trajectory `(q, v, a)` solves `IsQuadraticEL A Utilde q v a` if and only if it solves the
completely separated system `q̈_i + f_i'(q_i) = 0`. -/
theorem isQuadraticEL_iff_separated_of_nonSymmCompatCond {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (hcompat : NonSymmCompatCond A Utilde f)
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsQuadraticEL A Utilde q v a ↔
      (∀ t, HasDerivAt q (v t) t) ∧
        (∀ t, HasDerivAt v (a t) t) ∧
        (∀ t i, (a t).ofLp i + deriv (f i) ((q t).ofLp i) = 0) := by
  have hsame := (sameEulerLagrangeEqs_separated_iff hA hf).mpr hcompat
  rw [isQuadraticEL_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [← (sameEulerLagrangeEqs_iff A (separatedPotential f) Utilde).mp hsame (q t) (a t)]
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.zero_apply] at hi
    rwa [← partialDeriv_apply, partialDeriv_separatedPotential (fun k ↦ hf k ((q t).ofLp k)) i]
      at hi
  · ext i; simp only [Pi.add_apply, Pi.zero_apply]
    rw [← partialDeriv_apply, partialDeriv_separatedPotential (fun k ↦ hf k ((q t).ofLp k)) i]
    exact h i

/-- Trajectory-level equivalence between `IsQuadraticEL A Utilde` and
`IsCanonicalEL (separatedPotential f)` under `NonSymmCompatCond A Utilde f`. -/
theorem isQuadraticEL_iff_isCanonicalEL_separated {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A.det) {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i, Differentiable ℝ (f i)) (hcompat : NonSymmCompatCond A Utilde f)
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsQuadraticEL A Utilde q v a ↔ IsCanonicalEL (separatedPotential f) q v a := by
  have hsame := (sameEulerLagrangeEqs_separated_iff hA hf).mpr hcompat
  rw [isQuadraticEL_iff, isCanonicalEL_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  rw [← (sameEulerLagrangeEqs_iff A (separatedPotential f) Utilde).mp hsame (q t) (a t)]
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Pointwise variational Euler--Lagrange equation of an autonomous Lagrangian `L` at time `t`. -/
def IsGeneralELAt (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : Prop :=
  HasDerivAt q (v t) t ∧
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t

/-- Definitional unfolding of `IsGeneralELAt`. -/
theorem isGeneralELAt_def (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsGeneralELAt L q v t = (HasDerivAt q (v t) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t) := by rfl

@[simp]
theorem isGeneralELAt_iff (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    IsGeneralELAt L q v t ↔ HasDerivAt q (v t) t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t := by exact Iff.rfl

/-- `IsGeneralEL L q v` holds if and only if `IsGeneralELAt L q v t` holds at every time `t`. -/
theorem isGeneralEL_iff_forall_isGeneralELAt
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (q v : ℝ → EuclideanSpace ℝ (Fin n)) : IsGeneralEL L q v ↔ ∀ t, IsGeneralELAt L q v t := by
  simp [isGeneralEL_iff, isGeneralELAt_iff, forall_and]

private lemma isGeneralELAt_quadraticLagrangian_iff (A : Matrix (Fin n) (Fin n) ℝ)
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ Utilde)
    {q v : ℝ → EuclideanSpace ℝ (Fin n)} {a₀ : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a₀ t) :
    IsGeneralELAt (quadraticLagrangian A Utilde) q v t ↔
      ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ a₀.ofLp + (gradient Utilde (q t)).ofLp = 0 := by
  let S : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • (A + Aᵀ)
  let T := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.comp
    (mulVecCLM S)
  have hT : ∀ u, innerSL ℝ (mulVecCLM ((1 / 2 : ℝ) • (A + Aᵀ)) u) = T u := fun u ↦ by
    ext w; simp [T, S, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
  have hL : HasDerivAt (fun s ↦ T (v s)) (T a₀) t := T.hasFDerivAt.comp_hasDerivAt t hv
  rw [isGeneralELAt_iff]
  simp only [fderiv_snd_quadraticLagrangian, fderiv_fst_quadraticLagrangian A (hU (q t)), hT]
  have hzero : T a₀ = -(fderiv ℝ Utilde (q t)) ↔
      S *ᵥ a₀.ofLp + (gradient Utilde (q t)).ofLp = 0 := by
    rw [← add_eq_zero_iff_eq_neg, ← toDual_gradient]
    change InnerProductSpace.toDual ℝ _ (mulVecCLM S a₀) +
        InnerProductSpace.toDual ℝ _ (gradient Utilde (q t)) = 0 ↔ _
    rw [← map_add, map_eq_zero_iff _ (InnerProductSpace.toDual ℝ _).injective]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := congrArg WithLp.ofLp h
      rwa [WithLp.ofLp_add, WithLp.ofLp_zero, mulVecCLM_apply_ofLp] at h'
    · ext i; rw [WithLp.ofLp_add, WithLp.ofLp_zero, Pi.add_apply, mulVecCLM_apply_ofLp]
      exact congrFun h i
  exact ⟨fun ⟨_, hR⟩ ↦ hzero.mp (hL.unique hR), fun h ↦ ⟨hq, hL.congr_deriv (hzero.mpr h)⟩⟩

private lemma isGeneralELAt_canonicalLagrangian_iff {U : EuclideanSpace ℝ (Fin n) → ℝ}
    (hU : Differentiable ℝ U) {q v : ℝ → EuclideanSpace ℝ (Fin n)} {a₀ : EuclideanSpace ℝ (Fin n)}
    {t : ℝ} (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a₀ t) :
    IsGeneralELAt (canonicalLagrangian U) q v t ↔ a₀.ofLp + (gradient U (q t)).ofLp = 0 := by
  have h1 : quadraticLagrangian (1 : Matrix (Fin n) (Fin n) ℝ) U = canonicalLagrangian U := by
    funext ⟨x, u⟩; rw [quadraticLagrangian_apply, canonicalLagrangian_apply, Matrix.one_mulVec,
      ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hsym1 : ((1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + 1ᵀ)) = 1 := by ext; simp; ring
  rw [← h1, isGeneralELAt_quadraticLagrangian_iff 1 hU hq hv, hsym1, Matrix.one_mulVec]

/-- Repaired variational Euler--Lagrange equivalence for a non-symmetric kinetic matrix `A`:
because `quadraticLagrangian A Utilde` depends on velocities through `(1/2) • (A + Aᵀ)`, its
variational Euler--Lagrange equation coincides with that of
`canonicalLagrangian (separatedPotential f)` whenever `(1/2) • (A + Aᵀ)` is invertible and
`NonSymmCompatCond ((1/2) • (A + Aᵀ)) Utilde f` holds. -/
theorem isGeneralEL_quadraticLagrangian_iff_separated {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsym : IsUnit (((1 / 2 : ℝ) • (A + Aᵀ)).det))
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hUtilde : Differentiable ℝ Utilde)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i))
    (hcompat : NonSymmCompatCond ((1 / 2 : ℝ) • (A + Aᵀ)) Utilde f)
    {q v a : ℝ → EuclideanSpace ℝ (Fin n)}
    (hq : ∀ t, HasDerivAt q (v t) t) (hv : ∀ t, HasDerivAt v (a t) t) :
    IsGeneralEL (quadraticLagrangian A Utilde) q v ↔
      IsGeneralEL (canonicalLagrangian (separatedPotential f)) q v := by
  rw [isGeneralEL_quadraticLagrangian_iff A hUtilde hq hv,
    isQuadraticEL_iff_isCanonicalEL_separated hAsym hf hcompat,
    ← isGeneralEL_canonicalLagrangian_iff (differentiable_separatedPotential hf) hq hv]

/-- Pointwise variational Euler--Lagrange equivalence for `quadraticLagrangian A Utilde` and
`canonicalLagrangian (separatedPotential f)` holds along all twice-differentiable trajectories if
and only if `NonSymmCompatCond ((1/2) • (A + Aᵀ)) Utilde f` holds. -/
theorem isGeneralELAt_quadraticLagrangian_iff_separated_iff {A : Matrix (Fin n) (Fin n) ℝ}
    (hAsym : IsUnit (((1 / 2 : ℝ) • (A + Aᵀ)).det))
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} (hUtilde : Differentiable ℝ Utilde)
    {f : Fin n → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) :
    (∀ (q v a : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ),
      (∀ s, HasDerivAt q (v s) s) → (∀ s, HasDerivAt v (a s) s) →
      (IsGeneralELAt (quadraticLagrangian A Utilde) q v t ↔
        IsGeneralELAt (canonicalLagrangian (separatedPotential f)) q v t)) ↔
      NonSymmCompatCond ((1 / 2 : ℝ) • (A + Aᵀ)) Utilde f := by
  have hf_sep := differentiable_separatedPotential hf
  rw [← sameEulerLagrangeEqs_separated_iff hAsym hf, sameEulerLagrangeEqs_iff]; constructor
  · intro hall q₀ a₀
    let La : ℝ →L[ℝ] _ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) a₀
    let q : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ q₀ + La ((1 / 2 : ℝ) * s ^ 2)
    let v : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ La s
    have hquad : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) s s := fun s ↦
      ((hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hq : ∀ s, HasDerivAt q (v s) s := fun s ↦
      (La.hasFDerivAt.comp_hasDerivAt s (hquad s)).const_add q₀
    have hv : ∀ s, HasDerivAt v a₀ s := fun s ↦
      (La.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).congr_deriv (one_smul ℝ a₀)
    have h0 := (hall q v (fun _ ↦ a₀) 0 hq hv).symm
    rw [isGeneralELAt_canonicalLagrangian_iff hf_sep (hq 0) (hv 0),
      isGeneralELAt_quadraticLagrangian_iff A hUtilde (hq 0) (hv 0)] at h0
    simpa [q, La] using h0
  · intro hsame q v a t hq hv
    rw [isGeneralELAt_quadraticLagrangian_iff A hUtilde (hq t) (hv t),
      isGeneralELAt_canonicalLagrangian_iff hf_sep (hq t) (hv t), ← hsame (q t) (a t)]

end InverseEquivalence

/-! ### Integrability and quadratic potential characterization -/

section PotentialCharacterization

variable {n : ℕ}

private lemma fderiv_partialDeriv_of_nonSymmCompatCond {A : Matrix (Fin n) (Fin n) ℝ}
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ j, ContDiff ℝ 2 (f j)) (hcompat : NonSymmCompatCond A Utilde f)
    (i k : Fin n) (q : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (partialDeriv Utilde i) q (EuclideanSpace.single k (1 : ℝ)) =
      A i k * deriv (deriv (f k)) (q.ofLp k) := by
  have hfn : partialDeriv Utilde i =
      fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ j : Fin n, A i j * deriv (f j) (x.ofLp j) :=
    funext fun x ↦ (nonSymmCompatCond_iff A Utilde f).mp hcompat x i
  have hfd : HasFDerivAt (partialDeriv Utilde i)
      (∑ j : Fin n, (A i j * deriv (deriv (f j)) (q.ofLp j)) •
        (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) q := by
    rw [hfn]
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hdiff_j := (hf j).differentiable_deriv_two (q.ofLp j)
    refine ((hdiff_j.hasDerivAt.hasFDerivAt.comp q
      (hasFDerivAt_coord j q)).const_mul (A i j)).congr_fderiv ?_
    ext v; simp; ring
  rw [hfd.fderiv]
  simp [PiLp.single_apply]

/-- Mixed-partial integrability identity: if `Ũ` and each `f_j` are `C^2` and satisfy
`NonSymmCompatCond A Utilde f`, then `A_{ik} f_k''(t) = A_{ki} f_i''(s)` for all `i ≠ k` and all
`s, t ∈ ℝ`. -/
theorem offDiag_second_deriv_eq_of_nonSymmCompatCond {A : Matrix (Fin n) (Fin n) ℝ}
    {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hU : ContDiff ℝ 2 Utilde) (hf : ∀ j, ContDiff ℝ 2 (f j))
    (hcompat : NonSymmCompatCond A Utilde f) {i k : Fin n} (hik : i ≠ k) (s t : ℝ) :
    A i k * deriv (deriv (f k)) t = A k i * deriv (deriv (f i)) s := by
  let q : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j : Fin n ↦ if j = i then s else if j = k then t else 0)
  have hqi : q.ofLp i = s := by simp [q]
  have hqk : q.ofLp k = t := by simp [q, hik.symm]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ Utilde) q :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) q
  have hki : Optimization.hessianMatrix Utilde q k i = Optimization.hessianMatrix Utilde q i k :=
    congrFun (congrFun (Optimization.hessianMatrix_isSymm hU.contDiffAt).eq i) k
  rw [hessianMatrix_eq_fderiv_partialDeriv hdiff k i,
    hessianMatrix_eq_fderiv_partialDeriv hdiff i k,
    fderiv_partialDeriv_of_nonSymmCompatCond hf hcompat i k q,
    fderiv_partialDeriv_of_nonSymmCompatCond hf hcompat k i q, hqi, hqk] at hki
  exact hki

private lemma hasFDerivAt_inverseQuadraticPotential (A : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (C : ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (inverseQuadraticPotential A α β C)
      (∑ i : Fin n, ∑ j : Fin n,
        ((α j * A i j * q.ofLp j + β j * A i j) •
            (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) +
          (α j * A i j * q.ofLp i) •
            (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) q := by
  rw [inverseQuadraticPotential_def]
  refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_).add_const C
  have hterm := (((hasFDerivAt_coord i q).const_mul (α j * A i j)).mul
    (hasFDerivAt_coord j q)).add ((hasFDerivAt_coord i q).const_mul (β j * A i j))
  refine hterm.congr_fderiv ?_
  ext v; simp only [add_apply, smul_apply, smul_eq_mul, EuclideanSpace.coe_proj]; ring

/-- Partial derivative formula for `inverseQuadraticPotential A α β C` under the compatibility
condition `A_{ij} α_j = A_{ji} α_i`. -/
theorem partialDeriv_inverseQuadraticPotential {A : Matrix (Fin n) (Fin n) ℝ} {α β : Fin n → ℝ}
    (hα : ∀ i j, A i j * α j = A j i * α i) (C : ℝ) (q : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    partialDeriv (inverseQuadraticPotential A α β C) k q =
      ∑ j : Fin n, A k j * (2 * α j * q.ofLp j + β j) := by
  rw [partialDeriv_eq_fderiv, (hasFDerivAt_inverseQuadraticPotential A α β C q).fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, PiLp.single_apply, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsym : α k * A j k = A k j * α j := by rw [mul_comm, ← hα k j]
  calc
    α j * A k j * q.ofLp j + β j * A k j + α k * A j k * q.ofLp j
      = α j * A k j * q.ofLp j + β j * A k j + (A k j * α j) * q.ofLp j := by rw [hsym]
    _ = A k j * (2 * α j * q.ofLp j + β j) := by ring

private lemma deriv_quad_univariate (a b x : ℝ) :
    deriv (fun y : ℝ ↦ a * y ^ 2 + b * y) x = 2 * a * x + b := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y ^ 2) (a * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul a
  have h2 : HasDerivAt (fun y : ℝ ↦ b * y) (b * 1) x := (hasDerivAt_id x).const_mul b
  simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using (h1.fun_add h2).deriv

/-- Integrating a linear derivative `f'(x) = 2 a x + b` recovers the quadratic univariate
potential `f(x) = a x^2 + b x + f(0)`. -/
theorem univariate_potential_eq_quadratic {f : ℝ → ℝ} (hf : Differentiable ℝ f) {a b : ℝ}
    (hderiv : ∀ x, deriv f x = 2 * a * x + b) (x : ℝ) :
    f x = a * x ^ 2 + b * x + f 0 := by
  let g : ℝ → ℝ := fun y ↦ f y - (a * y ^ 2 + b * y)
  have hq_diff : Differentiable ℝ (fun y : ℝ ↦ a * y ^ 2 + b * y) :=
    ((differentiable_pow 2).const_mul a).add (differentiable_id.const_mul b)
  have hdg : ∀ y, deriv g y = 0 := fun y ↦ by
    have h2 : HasDerivAt (fun z : ℝ ↦ a * z ^ 2 + b * z) (2 * a * y + b) y := by
      simpa [deriv_quad_univariate a b y] using (hq_diff y).hasDerivAt
    have hsub := ((hf y).hasDerivAt.fun_sub h2).deriv
    change deriv g y = deriv f y - (2 * a * y + b) at hsub
    rw [hsub, hderiv y, sub_self]
  have hconst : g x = g 0 := is_const_of_deriv_eq_zero (hf.sub hq_diff) hdg x 0
  simp only [g] at hconst; linarith

/-- Sufficiency half of the quadratic potential characterization (holds for every matrix `A`):
whenever `α` satisfies `A_{ij} α_j = A_{ji} α_i`, `inverseQuadraticPotential A α β C` is `C^2`,
satisfies `NonSymmCompatCond` with `f_i(x) = α_i x^2 + β_i x`, and (when `A` is invertible)
reduces `IsQuadraticEL` to the decoupled harmonic-oscillator equations
`q̈_i + 2 α_i q_i + β_i = 0`. -/
theorem inverseQuadraticPotential_satisfies_condE (A : Matrix (Fin n) (Fin n) ℝ)
    (α β : Fin n → ℝ) (C : ℝ) (hα : ∀ i j, A i j * α j = A j i * α i) :
    ContDiff ℝ 2 (inverseQuadraticPotential A α β C) ∧
      NonSymmCompatCond A (inverseQuadraticPotential A α β C)
        (fun i x ↦ α i * x ^ 2 + β i * x) ∧
      (∀ i x, deriv (fun y ↦ α i * y ^ 2 + β i * y) x = 2 * α i * x + β i) ∧
      (IsUnit A.det → ∀ q v a,
        IsQuadraticEL A (inverseQuadraticPotential A α β C) q v a ↔
          (∀ t, HasDerivAt q (v t) t) ∧
            (∀ t, HasDerivAt v (a t) t) ∧
            (∀ t i, (a t).ofLp i + 2 * α i * (q t).ofLp i + β i = 0)) := by
  have hcont := contDiff_inverseQuadraticPotential A α β C 2
  have hderiv : ∀ i x, deriv (fun y ↦ α i * y ^ 2 + β i * y) x = 2 * α i * x + β i :=
    fun i x ↦ deriv_quad_univariate (α i) (β i) x
  have hcompat : NonSymmCompatCond A (inverseQuadraticPotential A α β C)
      (fun i x ↦ α i * x ^ 2 + β i * x) := by
    rw [nonSymmCompatCond_iff]; intro q k; rw [partialDeriv_inverseQuadraticPotential hα C q k]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hderiv j (q.ofLp j)]
  refine ⟨hcont, hcompat, hderiv, fun hA q v a ↦ ?_⟩
  have hf : ∀ i, Differentiable ℝ (fun y : ℝ ↦ α i * y ^ 2 + β i * y) :=
    fun i ↦ ((differentiable_pow 2).const_mul (α i)).add (differentiable_id.const_mul (β i))
  rw [isQuadraticEL_iff_separated_of_nonSymmCompatCond hA hf hcompat]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun t ↦
    forall_congr' fun i ↦ ?_
  rw [hderiv i ((q t).ofLp i)]; constructor <;> intro h <;> linarith

/-- Necessity and uniqueness half of the quadratic potential characterization under the sharp
non-degeneracy hypothesis `HasOffDiagColEntry A`: if `Ũ` and each `f_i` are `C^2` and satisfy
`NonSymmCompatCond A Utilde f`, then there exist `α, β : Fin n → ℝ` and `C : ℝ` such that
`A_{ij} α_j = A_{ji} α_i`, `f_i'(x) = 2 α_i x + β_i`, `Ũ = inverseQuadraticPotential A α β C`,
and (when `A` is invertible) every solution of `IsQuadraticEL A Utilde` obeys the decoupled
harmonic-oscillator equations `q̈_i + 2 α_i q_i + β_i = 0`. -/
theorem inverse_potential_characterization {A : Matrix (Fin n) (Fin n) ℝ}
    (hcol : HasOffDiagColEntry A) {Utilde : EuclideanSpace ℝ (Fin n) → ℝ} {f : Fin n → ℝ → ℝ}
    (hU : ContDiff ℝ 2 Utilde) (hf : ∀ i, ContDiff ℝ 2 (f i))
    (hcompat : NonSymmCompatCond A Utilde f) :
    ∃ (α β : Fin n → ℝ) (C : ℝ),
      (∀ i j, A i j * α j = A j i * α i) ∧
      (∀ i x, deriv (f i) x = 2 * α i * x + β i) ∧
      (∀ q, Utilde q = inverseQuadraticPotential A α β C q) ∧
      (IsUnit A.det → ∀ q v a, IsQuadraticEL A Utilde q v a →
        ∀ t i, (a t).ofLp i + 2 * α i * (q t).ofLp i + β i = 0) := by
  let α : Fin n → ℝ := fun i ↦ (1 / 2 : ℝ) * deriv (deriv (f i)) 0
  let β : Fin n → ℝ := fun i ↦ deriv (f i) 0
  have hsecond_const : ∀ i s, deriv (deriv (f i)) s = 2 * α i := fun i s ↦ by
    obtain ⟨k, hki, hAki⟩ := (hasOffDiagColEntry_iff A).mp hcol i
    have h1 := offDiag_second_deriv_eq_of_nonSymmCompatCond hU hf hcompat hki.symm s 0
    have h0 := offDiag_second_deriv_eq_of_nonSymmCompatCond hU hf hcompat hki.symm 0 0
    have hderiv2 : deriv (deriv (f i)) s = deriv (deriv (f i)) 0 :=
      mul_left_cancel₀ hAki (by linarith)
    simp only [α]; linarith
  have hfirst : ∀ i x, deriv (f i) x = 2 * α i * x + β i := fun i x ↦ by
    let g : ℝ → ℝ := fun y ↦ deriv (f i) y - 2 * α i * y
    have hdiff_df : Differentiable ℝ (deriv (f i)) := (hf i).differentiable_deriv_two
    have hdg : ∀ y, deriv g y = 0 := fun y ↦ by
      have hsub := ((hdiff_df y).hasDerivAt.fun_sub
        ((hasDerivAt_id y).const_mul (2 * α i))).deriv
      change deriv g y = deriv (deriv (f i)) y - 2 * α i * 1 at hsub
      rw [hsub, hsecond_const i y]; ring
    have hconst : g x = g 0 :=
      is_const_of_deriv_eq_zero (hdiff_df.sub (differentiable_id.const_mul (2 * α i))) hdg x 0
    simp only [g] at hconst; change deriv (f i) x = 2 * α i * x + deriv (f i) 0; linarith
  have hα : ∀ i j, A i j * α j = A j i * α i := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · have h := offDiag_second_deriv_eq_of_nonSymmCompatCond hU hf hcompat hij 0 0
      rw [hsecond_const j 0, hsecond_const i 0] at h; linarith
  let W : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun q ↦ Utilde q - inverseQuadraticPotential A α β 0 q
  have hW_diff : Differentiable ℝ W :=
    (hU.differentiable (by norm_num)).sub
      ((contDiff_inverseQuadraticPotential A α β 0 2).differentiable (by norm_num))
  have hW_fderiv : ∀ q, fderiv ℝ W q = 0 := fun q ↦ by
    have hsub : fderiv ℝ W q =
        fderiv ℝ Utilde q - fderiv ℝ (inverseQuadraticPotential A α β 0) q :=
      fderiv_sub (hU.differentiable (by norm_num) q)
        ((contDiff_inverseQuadraticPotential A α β 0 2).differentiable (by norm_num) q)
    have hbasis : ∀ k : Fin n, fderiv ℝ W q (EuclideanSpace.single k (1 : ℝ)) = 0 := fun k ↦ by
      rw [hsub, sub_apply, ← partialDeriv_eq_fderiv, ← partialDeriv_eq_fderiv,
        (nonSymmCompatCond_iff A Utilde f).mp hcompat q k,
        partialDeriv_inverseQuadraticPotential hα 0 q k]
      have hsum : (∑ j : Fin n, A k j * deriv (f j) (q.ofLp j)) =
          ∑ j : Fin n, A k j * (2 * α j * q.ofLp j + β j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hfirst j (q.ofLp j)]
      rw [hsum, sub_self]
    ext v
    have hv : v = ∑ k : Fin n, v.ofLp k • EuclideanSpace.single k (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    rw [hv, map_sum, zero_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [map_smul, hbasis k, smul_zero]
  let C : ℝ := W 0
  have hU_eq : ∀ q, Utilde q = inverseQuadraticPotential A α β C q := fun q ↦ by
    have hconst : W q = W 0 := is_const_of_fderiv_eq_zero hW_diff hW_fderiv q 0
    have hshift : inverseQuadraticPotential A α β C q = inverseQuadraticPotential A α β 0 q + C :=
      by simp [inverseQuadraticPotential_apply]
    rw [hshift]; dsimp only [W, C] at hconst ⊢; linarith
  refine ⟨α, β, C, hα, hfirst, hU_eq, fun hA q v a hEL t i ↦ ?_⟩
  have hf_diff : ∀ j, Differentiable ℝ (f j) := fun j ↦ (hf j).differentiable (by norm_num)
  have hti :=
    ((isQuadraticEL_iff_separated_of_nonSymmCompatCond hA hf_diff hcompat).mp hEL).2.2 t i
  rw [hfirst i ((q t).ofLp i)] at hti; linarith

end PotentialCharacterization

/-! ### Non-vacuity witness for the inverse potential characterization -/

section NonVacuityWitness

/-- Concrete invertible non-symmetric `2 × 2` kinetic matrix `[[1, 1], [-1, 1]]` witnessing
joint satisfiability of the hypotheses of `inverse_potential_characterization`. -/
def nonSymmExampleMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![-1, 1]]

/-- Definitional unfolding of `nonSymmExampleMatrix`. -/
theorem nonSymmExampleMatrix_def :
    nonSymmExampleMatrix = Matrix.of ![![1, 1], ![-1, 1]] := by rfl

@[simp]
theorem nonSymmExampleMatrix_apply (i j : Fin 2) :
    nonSymmExampleMatrix i j = ![![(1 : ℝ), 1], ![-1, 1]] i j := by rfl

/-- Concrete non-symmetric `2 × 2` witness jointly satisfying all hypotheses of
`inverse_potential_characterization` with non-vanishing quadratic coefficients `α ≠ 0`. -/
theorem nonSymmExample_joint_witness :
    ¬ nonSymmExampleMatrix.IsSymm ∧
      IsUnit nonSymmExampleMatrix.det ∧
      HasOffDiagColEntry nonSymmExampleMatrix ∧
      ∃ α β : Fin 2 → ℝ,
        α ≠ 0 ∧
        (∀ i j, nonSymmExampleMatrix i j * α j = nonSymmExampleMatrix j i * α i) ∧
        ContDiff ℝ 2 (inverseQuadraticPotential nonSymmExampleMatrix α β 0) ∧
        NonSymmCompatCond nonSymmExampleMatrix
          (inverseQuadraticPotential nonSymmExampleMatrix α β 0)
          (fun i x ↦ α i * x ^ 2 + β i * x) := by
  have hnsym : ¬ nonSymmExampleMatrix.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1
    norm_num [Matrix.transpose_apply] at h01
  have hdet : IsUnit nonSymmExampleMatrix.det := by
    rw [Matrix.det_fin_two]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hcol : HasOffDiagColEntry nonSymmExampleMatrix := by
    rw [hasOffDiagColEntry_iff, Fin.forall_fin_two]
    exact ⟨⟨1, by decide, by norm_num⟩, ⟨0, by decide, by norm_num⟩⟩
  let α : Fin 2 → ℝ := ![(1 : ℝ), -1]
  let β : Fin 2 → ℝ := ![(1 : ℝ), 2]
  have hα_ne : α ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [α] at h0
  have hα : ∀ i j, nonSymmExampleMatrix i j * α j = nonSymmExampleMatrix j i * α i := by
    rw [Fin.forall_fin_two]
    refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> constructor <;> norm_num [α]
  have hcond := inverseQuadraticPotential_satisfies_condE nonSymmExampleMatrix α β 0 hα
  exact ⟨hnsym, hdet, hcol, α, β, hα_ne, hα, hcond.1, hcond.2.1⟩

end NonVacuityWitness

end Papers.arxiv_2605_15679
