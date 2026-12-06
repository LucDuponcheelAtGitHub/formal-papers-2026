module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Orbit Processes, Rational Arrival Processes, and Riccati Algebra

This module formalizes the deterministic orbit dynamics, rational arrival process (RAP) jump
intensities and joint interarrival densities, two-space and multi-hyperplane terminating orbit
normalization conditions (including matrix-exponential Markov renewal embeddings), Sylvester
recurrences, nonsymmetric algebraic Riccati equations, and their bounded- and unbounded-variation
specializations for spectrally negative Lévy processes with matrix-exponential jumps.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped Matrix

namespace Papers.arxiv_2604_08889

/-! ### 1. Single-Space Orbit Dynamics and Rational Arrival Processes -/

section SingleSpaceOrbit

variable {ι : Type*} [Fintype ι]

/-- The affine normalization hyperplane `{a : ι → ℝ | a ⬝ᵥ 1 = 1}` for orbit states. -/
def orbitAffineHyperplane : Set (ι → ℝ) := {a | a ⬝ᵥ (1 : ι → ℝ) = 1}

/-- Membership characterization for `orbitAffineHyperplane`. -/
@[simp, grind =]
theorem mem_orbitAffineHyperplane_iff {a : ι → ℝ} :
    a ∈ (orbitAffineHyperplane : Set (ι → ℝ)) ↔ a ⬝ᵥ (1 : ι → ℝ) = 1 := by
  simp [orbitAffineHyperplane]

/-- The deterministic orbit vector field `a ↦ a ᵥ* C - (a ᵥ* C ⬝ᵥ 1) • a`. -/
def orbitVectorField (C : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  a ᵥ* C - (a ᵥ* C ⬝ᵥ (1 : ι → ℝ)) • a

/-- Entrywise expansion of `orbitVectorField`. -/
@[simp, grind =]
theorem orbitVectorField_apply (C : Matrix ι ι ℝ) (a : ι → ℝ) (i : ι) :
    orbitVectorField C a i = (a ᵥ* C) i - (a ᵥ* C ⬝ᵥ (1 : ι → ℝ)) * a i := by
  simp [orbitVectorField]

/-- The orbit vector field is tangent to the affine hyperplane `a ⬝ᵥ 1 = 1`. -/
theorem orbitVectorField_dotProduct_one {C : Matrix ι ι ℝ} {a : ι → ℝ}
    (ha : a ⬝ᵥ (1 : ι → ℝ) = 1) : orbitVectorField C a ⬝ᵥ (1 : ι → ℝ) = 0 := by
  simp [orbitVectorField, sub_dotProduct, smul_dotProduct, ha]

/-- Residual sojourn survival function `h ↦ a ᵥ* exp (h • C) ⬝ᵥ 1` in a single space. -/
def rapResidualSurvival [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (h : ℝ) : ℝ :=
  a ᵥ* NormedSpace.exp (h • C) ⬝ᵥ (1 : ι → ℝ)

/-- Evaluation of `rapResidualSurvival`. -/
@[simp, grind =]
theorem rapResidualSurvival_apply [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (h : ℝ) :
    rapResidualSurvival C a h = a ᵥ* NormedSpace.exp (h • C) ⬝ᵥ (1 : ι → ℝ) := by
  simp [rapResidualSurvival]

/-- At `h = 0`, the residual sojourn survival equals `a ⬝ᵥ 1`. -/
theorem rapResidualSurvival_zero [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) :
    rapResidualSurvival C a 0 = a ⬝ᵥ (1 : ι → ℝ) := by simp [rapResidualSurvival]

/-- The deterministic orbit flow `r ↦ (a ᵥ* exp (r • C) ⬝ᵥ 1)⁻¹ • (a ᵥ* exp (r • C))`. -/
def orbitFlow [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (r : ℝ) : ι → ℝ :=
  (rapResidualSurvival C a r)⁻¹ • (a ᵥ* NormedSpace.exp (r • C))

/-- Evaluation of `orbitFlow`. -/
@[simp, grind =]
theorem orbitFlow_apply [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (r : ℝ) :
    orbitFlow C a r = (rapResidualSurvival C a r)⁻¹ • (a ᵥ* NormedSpace.exp (r • C)) := by
  simp [orbitFlow]

/-- At `r = 0`, `orbitFlow C a 0 = a` whenever `a ⬝ᵥ 1 = 1`. -/
theorem orbitFlow_zero [DecidableEq ι] (C : Matrix ι ι ℝ) {a : ι → ℝ}
    (ha : a ⬝ᵥ (1 : ι → ℝ) = 1) : orbitFlow C a 0 = a := by simp [orbitFlow, ha]

/-- The orbit flow preserves normalization `orbitFlow C a r ⬝ᵥ 1 = 1` whenever the denominator
`a ᵥ* exp (r • C) ⬝ᵥ 1` is nonzero. -/
theorem orbitFlow_dotProduct_one [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) {r : ℝ}
    (hden : a ᵥ* NormedSpace.exp (r • C) ⬝ᵥ (1 : ι → ℝ) ≠ 0) :
    orbitFlow C a r ⬝ᵥ (1 : ι → ℝ) = 1 := by
  simp only [orbitFlow, rapResidualSurvival, smul_dotProduct, smul_eq_mul]
  exact inv_mul_cancel₀ hden

/-- Semigroup flow property of `orbitFlow`: evolving by `r` and then by `s` equals evolving by
`r + s` whenever the intermediate denominator is nonzero. -/
theorem orbitFlow_add [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) {r s : ℝ}
    (hden : a ᵥ* NormedSpace.exp (r • C) ⬝ᵥ (1 : ι → ℝ) ≠ 0) :
    orbitFlow C (orbitFlow C a r) s = orbitFlow C a (r + s) := by
  have hexp : NormedSpace.exp ((r + s) • C) =
      NormedSpace.exp (r • C) * NormedSpace.exp (s • C) := by
    rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl C).smul_left r).smul_right s)]
  set u := a ᵥ* NormedSpace.exp (r • C)
  set c := u ⬝ᵥ (1 : ι → ℝ)
  have hvec : (c⁻¹ • u) ᵥ* NormedSpace.exp (s • C) =
      c⁻¹ • (a ᵥ* NormedSpace.exp ((r + s) • C)) := by
    rw [Matrix.smul_vecMul, hexp, ← Matrix.vecMul_vecMul]
  simp only [orbitFlow, rapResidualSurvival]
  rw [hvec, smul_dotProduct, smul_eq_mul, mul_inv_rev, inv_inv, smul_smul,
    mul_assoc, mul_inv_cancel₀ hden, mul_one]

section OrbitDeriv

open scoped Matrix.Norms.L2Operator

private def vecMulLeftCLM (a : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] (ι → ℝ) where
  toLinearMap :=
    { toFun := fun M ↦ a ᵥ* M
      map_add' := fun M N ↦ Matrix.vecMul_add M N a
      map_smul' := fun r M ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_left_comm] }
  cont := by rw [continuous_pi_iff]; intro j; simp only [Matrix.vecMul, dotProduct]; fun_prop

private def dotOneCLM : (ι → ℝ) →L[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun v ↦ v ⬝ᵥ (1 : ι → ℝ)
      map_add' := fun v w ↦ add_dotProduct v w 1
      map_smul' := fun r v ↦ smul_dotProduct r v 1 }
  cont := by simp only [dotProduct]; fun_prop

private lemma hasDerivAt_exp_smul_mat [DecidableEq ι] (C : Matrix ι ι ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • C)) (NormedSpace.exp (r • C) * C) r := by
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const C r

private lemma hasDerivAt_vecMul_exp [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ a ᵥ* NormedSpace.exp (s • C))
      ((a ᵥ* NormedSpace.exp (r • C)) ᵥ* C) r :=
  ((vecMulLeftCLM a).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_exp_smul_mat C r)).congr_deriv
    (Matrix.vecMul_vecMul _ _ _).symm

/-- Derivative of the residual sojourn survival `s ↦ a ᵥ* exp (s • C) ⬝ᵥ 1`. -/
theorem hasDerivAt_rapResidualSurvival [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) (r : ℝ) :
    HasDerivAt (rapResidualSurvival C a)
      ((a ᵥ* NormedSpace.exp (r • C)) ᵥ* C ⬝ᵥ (1 : ι → ℝ)) r :=
  (dotOneCLM (ι := ι)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_vecMul_exp C a r)

/-- **Deterministic orbit ODE**: `s ↦ orbitFlow C a s` solves
`dA_s / ds = A_s C - (A_s C 1) A_s` at every `r` where `a ᵥ* exp (r • C) ⬝ᵥ 1 ≠ 0`. -/
theorem hasDerivAt_orbitFlow [DecidableEq ι] (C : Matrix ι ι ℝ) (a : ι → ℝ) {r : ℝ}
    (hden : a ᵥ* NormedSpace.exp (r • C) ⬝ᵥ (1 : ι → ℝ) ≠ 0) :
    HasDerivAt (orbitFlow C a) (orbitVectorField C (orbitFlow C a r)) r := by
  refine ((hasDerivAt_rapResidualSurvival C a r).inv hden |>.smul
    (hasDerivAt_vecMul_exp C a r)).congr_deriv ?_
  ext i
  simp only [Pi.inv_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    orbitVectorField, orbitFlow, rapResidualSurvival, Matrix.smul_vecMul, smul_dotProduct]
  ring

end OrbitDeriv

/-- Jump intensity `λ_N(a) = -(a ᵥ* C ⬝ᵥ 1)` of a rational arrival process at orbit state `a`. -/
def rapJumpIntensity (C : Matrix ι ι ℝ) (a : ι → ℝ) : ℝ :=
  -(a ᵥ* C ⬝ᵥ (1 : ι → ℝ))

/-- Evaluation of `rapJumpIntensity`. -/
@[simp, grind =]
theorem rapJumpIntensity_apply (C : Matrix ι ι ℝ) (a : ι → ℝ) :
    rapJumpIntensity C a = -(a ᵥ* C ⬝ᵥ (1 : ι → ℝ)) := by simp [rapJumpIntensity]

/-- Post-jump orbit state `(a ᵥ* D ⬝ᵥ 1)⁻¹ • (a ᵥ* D)` upon a RAP arrival from state `a`. -/
def rapPostJump (D : Matrix ι ι ℝ) (a : ι → ℝ) : ι → ℝ :=
  (a ᵥ* D ⬝ᵥ (1 : ι → ℝ))⁻¹ • (a ᵥ* D)

/-- Evaluation of `rapPostJump`. -/
@[simp, grind =]
theorem rapPostJump_apply (D : Matrix ι ι ℝ) (a : ι → ℝ) :
    rapPostJump D a = (a ᵥ* D ⬝ᵥ (1 : ι → ℝ))⁻¹ • (a ᵥ* D) := by simp [rapPostJump]

/-- The post-jump orbit state lies on the hyperplane `a' ⬝ᵥ 1 = 1` when `a ᵥ* D ⬝ᵥ 1 ≠ 0`. -/
theorem rapPostJump_dotProduct_one (D : Matrix ι ι ℝ) (a : ι → ℝ)
    (hden : a ᵥ* D ⬝ᵥ (1 : ι → ℝ) ≠ 0) :
    rapPostJump D a ⬝ᵥ (1 : ι → ℝ) = 1 := by
  simp only [rapPostJump, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ hden

/-- Non-terminating RAP normalization condition `C *ᵥ 1 + D *ᵥ 1 = 0`. -/
def IsNonTerminatingRAP (C D : Matrix ι ι ℝ) : Prop :=
  C *ᵥ (1 : ι → ℝ) + D *ᵥ (1 : ι → ℝ) = 0

/-- Characterization of `IsNonTerminatingRAP`. -/
@[simp, grind =]
theorem isNonTerminatingRAP_iff {C D : Matrix ι ι ℝ} :
    IsNonTerminatingRAP C D ↔ C *ᵥ (1 : ι → ℝ) + D *ᵥ (1 : ι → ℝ) = 0 := by
  simp [IsNonTerminatingRAP]

/-- Under `C *ᵥ 1 + D *ᵥ 1 = 0`, the jump intensity equals `a ᵥ* D ⬝ᵥ 1`. -/
theorem rapJumpIntensity_eq_vecMul_dotProduct_one {C D : Matrix ι ι ℝ}
    (hCD : IsNonTerminatingRAP C D) (a : ι → ℝ) :
    rapJumpIntensity C a = a ᵥ* D ⬝ᵥ (1 : ι → ℝ) := by
  have h1 : a ⬝ᵥ (C *ᵥ (1 : ι → ℝ) + D *ᵥ (1 : ι → ℝ)) = 0 := by rw [hCD, dotProduct_zero]
  rw [dotProduct_add, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec] at h1
  simp only [rapJumpIntensity]; linarith

/-- Recursive matrix product `∏_{k=0}^{n-1} exp (x_k • C) * D` entering the RAP joint density. -/
def rapTransitionProd [DecidableEq ι] (C D : Matrix ι ι ℝ) :
    ∀ {n : ℕ}, (Fin n → ℝ) → Matrix ι ι ℝ
  | 0, _ => 1
  | _ + 1, x =>
      rapTransitionProd C D (Fin.init x) * (NormedSpace.exp (x (Fin.last _) • C) * D)

/-- Base case of `rapTransitionProd` for `n = 0`. -/
@[simp, grind =]
theorem rapTransitionProd_zero [DecidableEq ι] (C D : Matrix ι ι ℝ) (x : Fin 0 → ℝ) :
    rapTransitionProd C D x = 1 := by simp [rapTransitionProd]

/-- Inductive step of `rapTransitionProd` on `Fin.snoc`. -/
@[simp, grind =]
theorem rapTransitionProd_snoc [DecidableEq ι] (C D : Matrix ι ι ℝ) {n : ℕ}
    (x : Fin n → ℝ) (u : ℝ) :
    rapTransitionProd C D (Fin.snoc (α := fun _ ↦ ℝ) x u) =
      rapTransitionProd C D x * (NormedSpace.exp (u • C) * D) := by simp [rapTransitionProd]

private lemma fin_init_cons {n : ℕ} (u : ℝ) (x : Fin (n + 1) → ℝ) :
    Fin.init (Fin.cons (α := fun _ ↦ ℝ) u x) = Fin.cons (α := fun _ ↦ ℝ) u (Fin.init x) := by
  ext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.init]

/-- Head decomposition of `rapTransitionProd` on `Fin.cons`. -/
theorem rapTransitionProd_cons [DecidableEq ι] (C D : Matrix ι ι ℝ) {n : ℕ}
    (u : ℝ) (x : Fin n → ℝ) :
    rapTransitionProd C D (Fin.cons (α := fun _ ↦ ℝ) u x) =
      (NormedSpace.exp (u • C) * D) * rapTransitionProd C D x := by
  induction n with
  | zero =>
    rw [Subsingleton.elim x (Fin.init (Fin.cons (α := fun _ ↦ ℝ) u x))]
    simp [rapTransitionProd]
  | succ n ih =>
    rw [rapTransitionProd, fin_init_cons, Fin.cons_last, ih, Matrix.mul_assoc, rapTransitionProd]

/-- Joint density `f_{N,p}(x_1, …, x_{n+1}) = α e^{C x_1} D ⋯ e^{C x_{n+1}} (-C 1)` of the
first `n + 1` interarrival times of a RAP with parameters `(α, C, D)`. -/
def rapJointDensity [DecidableEq ι] (α : ι → ℝ) (C D : Matrix ι ι ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) : ℝ :=
  (α ᵥ* rapTransitionProd C D (Fin.init x) ᵥ* NormedSpace.exp (x (Fin.last n) • C)) ⬝ᵥ
    (-(C *ᵥ (1 : ι → ℝ)))

/-- Evaluation of `rapJointDensity` for `n = 0` (single interarrival time). -/
@[simp, grind =]
theorem rapJointDensity_zero [DecidableEq ι] (α : ι → ℝ) (C D : Matrix ι ι ℝ) (x : Fin 1 → ℝ) :
    rapJointDensity α C D x =
      (α ᵥ* NormedSpace.exp (x 0 • C)) ⬝ᵥ (-(C *ᵥ (1 : ι → ℝ))) := by simp [rapJointDensity]

/-- Evaluation of `rapJointDensity` on `Fin.snoc`. -/
theorem rapJointDensity_snoc [DecidableEq ι] (α : ι → ℝ) (C D : Matrix ι ι ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) (u : ℝ) :
    rapJointDensity α C D (Fin.snoc (α := fun _ ↦ ℝ) x u) =
      ((α ᵥ* rapTransitionProd C D x) ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ
        (-(C *ᵥ (1 : ι → ℝ))) := by simp [rapJointDensity]

/-- Head decomposition of `rapJointDensity` on `Fin.cons`. -/
theorem rapJointDensity_cons [DecidableEq ι] (α : ι → ℝ) (C D : Matrix ι ι ℝ) {n : ℕ}
    (u : ℝ) (x : Fin (n + 1) → ℝ) :
    rapJointDensity α C D (Fin.cons (α := fun _ ↦ ℝ) u x) =
      rapJointDensity (α ᵥ* (NormedSpace.exp (u • C) * D)) C D x := by
  simp only [rapJointDensity, fin_init_cons, Fin.cons_last, rapTransitionProd_cons,
    Matrix.vecMul_vecMul]

/-- **Renewal factorization**: when `C = T` and `D = vecMulVec t α` with `t = -T *ᵥ 1`, the joint
`n`-interarrival density factors as the product of i.i.d. matrix-exponential densities
`∏ k, (α ᵥ* exp (x k • T) ⬝ᵥ (-T *ᵥ 1))`. -/
theorem rapJointDensity_renewal [DecidableEq ι] (α : ι → ℝ) (T : Matrix ι ι ℝ) {n : ℕ}
    (x : Fin (n + 1) → ℝ) :
    rapJointDensity α T (Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) α) x =
      ∏ k : Fin (n + 1), (α ᵥ* NormedSpace.exp (x k • T)) ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))) := by
  induction n with
  | zero => simp [rapJointDensity_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    have hinit : (∏ i : Fin (n + 1),
        (α ᵥ* NormedSpace.exp (x i.castSucc • T)) ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) =
        rapJointDensity α T (Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) α) (Fin.init x) :=
      (ih (Fin.init x)).symm
    rw [hinit]
    simp only [rapJointDensity, rapTransitionProd, ← Matrix.vecMul_vecMul,
      Matrix.vecMul_vecMulVec, Matrix.smul_vecMul, smul_dotProduct, smul_eq_mul]

private lemma continuous_exp_smul_mat [DecidableEq ι] (C : Matrix ι ι ℝ) :
    Continuous (fun u : ℝ ↦ NormedSpace.exp (u • C)) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma abs_vecMul_exp_dotProduct_le [DecidableEq ι] {C : Matrix ι ι ℝ}
    {K a u : ℝ} (hdecay : ∀ i j : ι, |NormedSpace.exp (u • C) i j| ≤ K * Real.exp (-a * u))
    (β v : ι → ℝ) :
    |(β ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ (-v)| ≤
      (∑ i : ι, |β i|) * (K * Real.exp (-a * u)) * (∑ j : ι, |v j|) := by
  simp only [dotProduct, Matrix.vecMul, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, abs_neg]
  calc |∑ j : ι, (∑ i : ι, β i * NormedSpace.exp (u • C) i j) * v j|
      ≤ ∑ j : ι, (∑ i : ι, |β i| * (K * Real.exp (-a * u))) * |v j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (abs_nonneg _)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hdecay i j) (abs_nonneg _)
    _ = (∑ i : ι, |β i|) * (K * Real.exp (-a * u)) * (∑ j : ι, |v j|) := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]

/-- Single-horizon integral `∫ u in Ioi 0, (β ᵥ* exp (u • C)) ⬝ᵥ (-C *ᵥ 1) = β ⬝ᵥ 1` for a
Hurwitz-stable generator `C`. -/
theorem integral_Ioi_rap_exit [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.IsHurwitzStable)
    (β : ι → ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), (β ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ (-(C *ᵥ (1 : ι → ℝ))) =
      β ⬝ᵥ (1 : ι → ℝ) := by
  let g : ℝ → ℝ := fun u ↦ -(β ᵥ* NormedSpace.exp (u • C) ⬝ᵥ (1 : ι → ℝ))
  let g' : ℝ → ℝ := fun u ↦ (β ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ (-(C *ᵥ (1 : ι → ℝ)))
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (g' u) u := fun u _ ↦
    (hasDerivAt_rapResidualSurvival C β u).neg.congr_deriv
      (by simp only [g', dotProduct_neg, Matrix.dotProduct_mulVec])
  have hexp := continuous_exp_smul_mat C
  have hcont : Continuous g' := by simp only [g', dotProduct, Matrix.vecMul]; fun_prop
  obtain ⟨K, a, _, ha, hdecay⟩ := hC.exists_l2_opNorm_exp_smul_le
  set B : ℝ := (∑ i : ι, |β i|) * K * (∑ j : ι, |(C *ᵥ (1 : ι → ℝ)) j|)
  have hdom : IntegrableOn (fun u : ℝ ↦ B * Real.exp (-a * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0).const_mul B
  have hint : IntegrableOn g' (Set.Ioi (0 : ℝ)) := by
    refine hdom.mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [Real.norm_eq_abs]
    open scoped Matrix.Norms.L2Operator in
    exact (abs_vecMul_exp_dotProduct_le (fun i j ↦
      (Matrix.norm_apply_le_l2_opNorm _ i j).trans (hdecay u (le_of_lt hu))) β _).trans_eq
      (by simp only [B]; ring)
  have htend : Tendsto g atTop (𝓝 0) := by
    have hcont_g : Continuous (fun M : Matrix ι ι ℝ ↦ -(β ᵥ* M ⬝ᵥ (1 : ι → ℝ))) := by
      simp only [dotProduct, Matrix.vecMul]; fun_prop
    rw [← show -(β ᵥ* (0 : Matrix ι ι ℝ) ⬝ᵥ (1 : ι → ℝ)) = 0 by simp]
    exact hcont_g.continuousAt.tendsto.comp hC.tendsto_exp_smul_atTop_zero
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp only [g, zero_smul, NormedSpace.exp_zero, Matrix.vecMul_one]
  ring

private lemma continuous_rapTransitionProd [DecidableEq ι] (C D : Matrix ι ι ℝ) :
    ∀ {n : ℕ}, Continuous (rapTransitionProd C D (n := n))
  | 0 => continuous_const
  | _ + 1 =>
    (continuous_rapTransitionProd C D).comp (continuous_pi fun _ ↦ continuous_apply _)
      |>.mul (((continuous_exp_smul_mat C).comp (continuous_apply _)).mul continuous_const)

private lemma continuous_rapJointDensity [DecidableEq ι] (α : ι → ℝ) (C D : Matrix ι ι ℝ)
    {n : ℕ} : Continuous (rapJointDensity α C D (n := n)) :=
  ((continuous_const.matrix_vecMul ((continuous_rapTransitionProd C D).comp
    (continuous_pi fun _ ↦ continuous_apply _))).matrix_vecMul
    ((continuous_exp_smul_mat C).comp (continuous_apply _))).dotProduct continuous_const

private lemma norm_rapJointDensity_le [DecidableEq ι] {C : Matrix ι ι ℝ} (hC : C.IsHurwitzStable)
    (D : Matrix ι ι ℝ) :
    ∃ (B a : ℝ), 0 < B ∧ 0 < a ∧ ∀ {n : ℕ} (α : ι → ℝ) (x : Fin (n + 1) → ℝ),
      (∀ k, 0 ≤ x k) →
      ‖rapJointDensity α C D x‖ ≤
        (∑ i : ι, |α i|) * B ^ (n + 1) * ∏ k : Fin (n + 1), Real.exp (-a * x k) := by
  obtain ⟨K, a, hK, ha, hdecay⟩ := hC.exists_l2_opNorm_exp_smul_le
  set cardI : ℝ := max 1 (Fintype.card ι : ℝ)
  set normD : ℝ := (∑ p : ι × ι, |D p.1 p.2|) + 1
  set normT : ℝ := ∑ j : ι, |(C *ᵥ (1 : ι → ℝ)) j|
  set B : ℝ := max 1 (cardI ^ 2 * K * (normD + normT))
  have hcard : (Fintype.card ι : ℝ) ≤ cardI := le_max_right _ _
  have hcard1 : (1 : ℝ) ≤ cardI := le_max_left _ _
  have hnormT : 0 ≤ normT := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hnormD : 0 ≤ normD := by positivity
  have hKT : K * normT ≤ B := by
    calc K * normT = 1 * K * (0 + normT) := by ring
      _ ≤ cardI ^ 2 * K * (normD + normT) := by gcongr; exact one_le_pow₀ hcard1
      _ ≤ B := le_max_right _ _
  have hKD : (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (K * normD)) ≤ B := by
    have hcard2 : (Fintype.card ι : ℝ) ^ 2 ≤ cardI ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2
    calc (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) * (K * normD))
        = (Fintype.card ι : ℝ) ^ 2 * K * normD := by ring
      _ ≤ cardI ^ 2 * K * normD := by gcongr
      _ ≤ cardI ^ 2 * K * (normD + normT) := by gcongr; linarith
      _ ≤ B := le_max_right _ _
  refine ⟨B, a, by positivity, ha, ?_⟩
  intro n
  induction n with
  | zero =>
    intro α x hx
    rw [Real.norm_eq_abs, rapJointDensity_zero, Fin.prod_univ_one]
    have hsum : 0 ≤ ∑ i : ι, |α i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hexp : 0 ≤ Real.exp (-a * x 0) := Real.exp_nonneg _
    open scoped Matrix.Norms.L2Operator in
    refine (abs_vecMul_exp_dotProduct_le (fun i j ↦
      (Matrix.norm_apply_le_l2_opNorm _ i j).trans (hdecay (x 0) (hx 0))) α _).trans ?_
    rw [pow_one]
    calc (∑ i : ι, |α i|) * (K * Real.exp (-a * x 0)) * normT
        = (∑ i : ι, |α i|) * (K * normT) * Real.exp (-a * x 0) := by ring
      _ ≤ (∑ i : ι, |α i|) * B * Real.exp (-a * x 0) := by gcongr
  | succ n ih =>
    intro α x hx
    rw [← Fin.cons_self_tail x, rapJointDensity_cons]
    have hprod :
        ∏ k : Fin (n + 2), Real.exp (-a * (Fin.cons (α := fun _ ↦ ℝ) (x 0) (Fin.tail x)) k) =
        Real.exp (-a * x 0) * ∏ k : Fin (n + 1), Real.exp (-a * Fin.tail x k) := by
      rw [Fin.prod_univ_succ]; simp
    rw [hprod]
    have hsum : 0 ≤ ∑ i : ι, |α i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hexp0 : 0 ≤ Real.exp (-a * x 0) := Real.exp_nonneg _
    have hvec : ∑ j : ι, |(α ᵥ* (NormedSpace.exp (x 0 • C) * D)) j| ≤
        (∑ i : ι, |α i|) * B * Real.exp (-a * x 0) := by
      calc ∑ j : ι, |(α ᵥ* (NormedSpace.exp (x 0 • C) * D)) j|
          ≤ ∑ j : ι, ∑ i : ι, |α i| * ∑ k : ι, (K * Real.exp (-a * x 0)) * normD := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ ?_)) (abs_nonneg _)
            rw [abs_mul]
            refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
            · open scoped Matrix.Norms.L2Operator in
              exact (Matrix.norm_apply_le_l2_opNorm _ i k).trans (hdecay (x 0) (hx 0))
            · have hle : |D k j| ≤ ∑ p : ι × ι, |D p.1 p.2| :=
                Finset.single_le_sum (f := fun p : ι × ι ↦ |D p.1 p.2|)
                  (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (k, j))
              linarith
        _ ≤ (∑ i : ι, |α i|) * B * Real.exp (-a * x 0) := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
            calc (Fintype.card ι : ℝ) * ((∑ i : ι, |α i|) *
                  ((Fintype.card ι : ℝ) * (K * Real.exp (-a * x 0) * normD)))
                = ((∑ i : ι, |α i|) * ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) *
                  (K * normD)))) * Real.exp (-a * x 0) := by ring
              _ ≤ ((∑ i : ι, |α i|) * B) * Real.exp (-a * x 0) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKD hsum) hexp0
    have hexp_tail : 0 ≤ ∏ k : Fin (n + 1), Real.exp (-a * Fin.tail x k) :=
      Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _
    have hB : 0 ≤ B ^ (n + 1) := by positivity
    calc ‖rapJointDensity (α ᵥ* (NormedSpace.exp (x 0 • C) * D)) C D (Fin.tail x)‖
        ≤ (∑ j : ι, |(α ᵥ* (NormedSpace.exp (x 0 • C) * D)) j|) * B ^ (n + 1) *
            ∏ k : Fin (n + 1), Real.exp (-a * Fin.tail x k) :=
          ih (α ᵥ* (NormedSpace.exp (x 0 • C) * D)) (Fin.tail x) fun k ↦ hx k.succ
      _ ≤ ((∑ i : ι, |α i|) * B * Real.exp (-a * x 0)) * B ^ (n + 1) *
            ∏ k : Fin (n + 1), Real.exp (-a * Fin.tail x k) := by gcongr
      _ = (∑ i : ι, |α i|) * B ^ (n + 1 + 1) *
            (Real.exp (-a * x 0) * ∏ k : Fin (n + 1), Real.exp (-a * Fin.tail x k)) := by
          rw [pow_succ']; ring

private lemma preimage_piFinSuccAbove_zero_Ioi (m : ℕ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0) ⁻¹'
        ((Set.Ioi (0 : ℝ)) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ))) =
      (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)) := by
  ext x
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_pi, Set.mem_univ, forall_true_left,
    MeasurableEquiv.piFinSuccAbove_apply]
  exact ⟨fun ⟨h0, htail⟩ i ↦ Fin.cases h0 htail i, fun hx ↦ ⟨hx 0, fun j ↦ hx j.succ⟩⟩

private lemma integrableOn_exp_prod {a : ℝ} (ha : 0 < a) :
    ∀ (m : ℕ), IntegrableOn (fun x : Fin m → ℝ ↦ ∏ k : Fin m, Real.exp (-a * x k))
      (Set.univ.pi fun _ ↦ Set.Ioi (0 : ℝ))
  | 0 => by
    rw [show (fun x : Fin 0 → ℝ ↦ ∏ k : Fin 0, Real.exp (-a * x k)) = fun _ ↦ 1 from rfl]
    exact integrableOn_const (by simp)
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    have h1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-a * u)) (Set.Ioi (0 : ℝ)) :=
      integrableOn_exp_mul_Ioi (a := -a) (by linarith) 0
    have hprod : IntegrableOn
        (fun p : ℝ × (Fin m → ℝ) ↦ Real.exp (-a * p.1) * ∏ k : Fin m, Real.exp (-a * p.2 k))
        ((Set.Ioi (0 : ℝ)) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ))) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact h1.integrable.mul_prod (integrableOn_exp_prod ha m).integrable
    have hcomp := (hmp.integrableOn_comp_preimage e.measurableEmbedding
      (f := fun p : ℝ × (Fin m → ℝ) ↦
        Real.exp (-a * p.1) * ∏ k : Fin m, Real.exp (-a * p.2 k))).mpr hprod
    rw [preimage_piFinSuccAbove_zero_Ioi m] at hcomp
    refine hcomp.congr_fun (fun x _ ↦ ?_) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]
    rfl

private lemma integrableOn_rapJointDensity [DecidableEq ι] {C : Matrix ι ι ℝ}
    (hC : C.IsHurwitzStable) (D : Matrix ι ι ℝ) (α : ι → ℝ) (n : ℕ) :
    IntegrableOn (rapJointDensity α C D (n := n))
      (Set.univ.pi fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)) := by
  obtain ⟨B, a, _, ha, hle⟩ := norm_rapJointDensity_le hC D
  refine ((integrableOn_exp_prod ha (n + 1)).const_mul
      ((∑ i : ι, |α i|) * B ^ (n + 1))).mono'
    (continuous_rapJointDensity α C D).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)] with x hx
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Ioi] at hx
  exact (hle α x fun k ↦ le_of_lt (hx k)).trans_eq (by ring)

private lemma setIntegral_piFinSuccAbove_zero {m : ℕ} {f : (Fin (m + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (Set.univ.pi fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ))) :
    ∫ x in Set.univ.pi (fun _ : Fin (m + 1) ↦ Set.Ioi (0 : ℝ)), f x =
      ∫ u in Set.Ioi (0 : ℝ),
        ∫ y in Set.univ.pi (fun _ : Fin m ↦ Set.Ioi (0 : ℝ)),
          f ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm (u, y)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hmp : MeasurePreserving e volume volume :=
    MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have hrw : f = (fun p : ℝ × (Fin m → ℝ) ↦ f (e.symm p)) ∘ e := by ext x; simp
  rw [← preimage_piFinSuccAbove_zero_Ioi m, hrw] at hf ⊢
  have hint : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ f (e.symm p))
      ((Set.Ioi (0 : ℝ)) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ))) :=
    (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp hf
  simp only [Function.comp_apply]
  rw [hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ f (e.symm p))
    ((Set.Ioi (0 : ℝ)) ×ˢ (Set.univ.pi fun _ : Fin m ↦ Set.Ioi (0 : ℝ))),
    Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
    MeasureTheory.setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
      fun y _ ↦ congrArg f (congrArg e.symm (e.apply_symm_apply (u, y)).symm)

/-- Total mass identity for the `(n + 1)`-interarrival density of a non-terminating RAP with
Hurwitz-stable generator `C`: integrating over `(0, ∞)^{n+1}` yields `α ⬝ᵥ 1`. -/
theorem integral_rapJointDensity_eq [DecidableEq ι] {C D : Matrix ι ι ℝ}
    (hC : C.IsHurwitzStable) (hCD : IsNonTerminatingRAP C D) (α : ι → ℝ) :
    ∀ (n : ℕ),
      ∫ x in Set.univ.pi (fun _ : Fin (n + 1) ↦ Set.Ioi (0 : ℝ)),
        rapJointDensity α C D x = α ⬝ᵥ (1 : ι → ℝ)
  | 0 => by
    rw [setIntegral_piFinSuccAbove_zero (integrableOn_rapJointDensity hC D α 0)]
    have hinner : ∀ u : ℝ,
        ∫ y in Set.univ.pi (fun _ : Fin 0 ↦ Set.Ioi (0 : ℝ)),
          rapJointDensity α C D
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 1 ↦ ℝ) 0).symm (u, y)) =
        (α ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ (-(C *ᵥ (1 : ι → ℝ))) := fun u ↦ by
      simp only [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons,
        rapJointDensity_zero, Fin.cons_zero, setIntegral_const]
      rw [show (Set.univ.pi fun _ : Fin 0 ↦ Set.Ioi (0 : ℝ)) =
            Set.univ.pi fun _ : Fin 0 ↦ Set.univ by ext y; simp,
        Measure.real_def, volume_pi_pi, Fin.prod_univ_zero, ENNReal.toReal_one, one_smul]
    simp_rw [hinner]
    exact integral_Ioi_rap_exit hC α
  | n + 1 => by
    rw [setIntegral_piFinSuccAbove_zero (integrableOn_rapJointDensity hC D α (n + 1))]
    simp_rw [MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons, rapJointDensity_cons,
      integral_rapJointDensity_eq hC hCD _ n]
    have hrew : ∀ u : ℝ,
        (α ᵥ* (NormedSpace.exp (u • C) * D)) ⬝ᵥ (1 : ι → ℝ) =
        (α ᵥ* NormedSpace.exp (u • C)) ⬝ᵥ (-(C *ᵥ (1 : ι → ℝ))) := fun u ↦ by
      rw [← Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec, eq_neg_of_add_eq_zero_right hCD]
    simp_rw [hrew]
    exact integral_Ioi_rap_exit hC α

end SingleSpaceOrbit

/-! ### 2. Two-Space and Multi-Hyperplane Terminating Orbit Processes (Example 4.2) -/

section TwoSpaceAndHyperplaneOrbit

/-- Terminating two-space RAP normalization condition
`Cpos *ᵥ 1 + DposNeg *ᵥ 1 ≤ 0 ∧ Cneg *ᵥ 1 + DnegPos *ᵥ 1 ≤ 0`. -/
def IsTerminatingTwoSpaceRAP {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (Cneg : Matrix κNeg κNeg ℝ)
    (DposNeg : Matrix κPos κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) : Prop :=
  Cpos *ᵥ (1 : κPos → ℝ) + DposNeg *ᵥ (1 : κNeg → ℝ) ≤ 0 ∧
    Cneg *ᵥ (1 : κNeg → ℝ) + DnegPos *ᵥ (1 : κPos → ℝ) ≤ 0

/-- Characterization of `IsTerminatingTwoSpaceRAP`. -/
@[simp, grind =]
theorem isTerminatingTwoSpaceRAP_iff {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    {Cpos : Matrix κPos κPos ℝ} {Cneg : Matrix κNeg κNeg ℝ}
    {DposNeg : Matrix κPos κNeg ℝ} {DnegPos : Matrix κNeg κPos ℝ} :
    IsTerminatingTwoSpaceRAP Cpos Cneg DposNeg DnegPos ↔
      Cpos *ᵥ (1 : κPos → ℝ) + DposNeg *ᵥ (1 : κNeg → ℝ) ≤ 0 ∧
        Cneg *ᵥ (1 : κNeg → ℝ) + DnegPos *ᵥ (1 : κPos → ℝ) ≤ 0 := Iff.rfl

/-- Termination intensity deficit vector `-(Cpos *ᵥ 1 + DposNeg *ᵥ 1)` from region `𝒵⁺`. -/
def terminationIntensityPos {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (DposNeg : Matrix κPos κNeg ℝ) : κPos → ℝ :=
  -(Cpos *ᵥ (1 : κPos → ℝ) + DposNeg *ᵥ (1 : κNeg → ℝ))

/-- Entrywise evaluation of `terminationIntensityPos`. -/
@[simp, grind =]
theorem terminationIntensityPos_apply {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (DposNeg : Matrix κPos κNeg ℝ) (i : κPos) :
    terminationIntensityPos Cpos DposNeg i =
      -((Cpos *ᵥ (1 : κPos → ℝ)) i + (DposNeg *ᵥ (1 : κNeg → ℝ)) i) := by
  simp [terminationIntensityPos]

/-- Termination intensity deficit vector `-(Cneg *ᵥ 1 + DnegPos *ᵥ 1)` from region `𝒵⁻`. -/
def terminationIntensityNeg {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) : κNeg → ℝ :=
  -(Cneg *ᵥ (1 : κNeg → ℝ) + DnegPos *ᵥ (1 : κPos → ℝ))

/-- Entrywise evaluation of `terminationIntensityNeg`. -/
@[simp, grind =]
theorem terminationIntensityNeg_apply {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) (j : κNeg) :
    terminationIntensityNeg Cneg DnegPos j =
      -((Cneg *ᵥ (1 : κNeg → ℝ)) j + (DnegPos *ᵥ (1 : κPos → ℝ)) j) := by
  simp [terminationIntensityNeg]

/-- Nonnegativity of termination intensity vectors for a terminating two-space RAP. -/
theorem IsTerminatingTwoSpaceRAP.nonneg_terminationIntensity {κPos κNeg : Type*}
    [Fintype κPos] [Fintype κNeg] {Cpos : Matrix κPos κPos ℝ} {Cneg : Matrix κNeg κNeg ℝ}
    {DposNeg : Matrix κPos κNeg ℝ} {DnegPos : Matrix κNeg κPos ℝ}
    (h : IsTerminatingTwoSpaceRAP Cpos Cneg DposNeg DnegPos) :
    0 ≤ terminationIntensityPos Cpos DposNeg ∧ 0 ≤ terminationIntensityNeg Cneg DnegPos :=
  ⟨neg_nonneg.mpr h.1, neg_nonneg.mpr h.2⟩

/-- Sojourn exit intensity identity on `𝒵⁺`:
`-a ⬝ᵥ (Cpos *ᵥ 1 + DposNeg *ᵥ 1) + (a ᵥ* DposNeg ⬝ᵥ 1) = -(a ᵥ* Cpos ⬝ᵥ 1)`. -/
theorem twoSpace_sojournIntensity_pos {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (DposNeg : Matrix κPos κNeg ℝ) (a : κPos → ℝ) :
    a ⬝ᵥ terminationIntensityPos Cpos DposNeg + (a ᵥ* DposNeg ⬝ᵥ (1 : κNeg → ℝ)) =
      -(a ᵥ* Cpos ⬝ᵥ (1 : κPos → ℝ)) := by
  simp only [terminationIntensityPos, dotProduct_neg, dotProduct_add, Matrix.dotProduct_mulVec]
  ring

/-- Sojourn exit intensity identity on `𝒵⁻`:
`-b ⬝ᵥ (Cneg *ᵥ 1 + DnegPos *ᵥ 1) + (b ᵥ* DnegPos ⬝ᵥ 1) = -(b ᵥ* Cneg ⬝ᵥ 1)`. -/
theorem twoSpace_sojournIntensity_neg {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) (b : κNeg → ℝ) :
    b ⬝ᵥ terminationIntensityNeg Cneg DnegPos + (b ᵥ* DnegPos ⬝ᵥ (1 : κPos → ℝ)) =
      -(b ᵥ* Cneg ⬝ᵥ (1 : κNeg → ℝ)) := by
  simp only [terminationIntensityNeg, dotProduct_neg, dotProduct_add, Matrix.dotProduct_mulVec]
  ring

/-- Orthogonal embedding of a component vector `a : κ i → ℝ` into the direct-sum ambient space
`(Σ j : I, κ j) → ℝ` at block `i`. -/
def hyperplaneEmbed {I : Type*} [DecidableEq I] {κ : I → Type*} (i : I) (a : κ i → ℝ) :
    (Σ j : I, κ j) → ℝ :=
  fun p ↦ if h : p.1 = i then a (h ▸ p.2) else 0

/-- Evaluation of `hyperplaneEmbed` on its own block `i`. -/
@[simp, grind =]
theorem hyperplaneEmbed_apply_self {I : Type*} [DecidableEq I] {κ : I → Type*} (i : I)
    (a : κ i → ℝ) (k : κ i) : hyperplaneEmbed i a ⟨i, k⟩ = a k := by simp [hyperplaneEmbed]

/-- Evaluation of `hyperplaneEmbed` on a distinct block `j ≠ i`. -/
@[simp]
theorem hyperplaneEmbed_apply_ne {I : Type*} [DecidableEq I] {κ : I → Type*} {i j : I}
    (hij : j ≠ i) (a : κ i → ℝ) (k : κ j) :
    hyperplaneEmbed i a ⟨j, k⟩ = 0 := by simp [hyperplaneEmbed, hij]

/-- `hyperplaneEmbed` preserves the affine hyperplane sum `a ⬝ᵥ 1`. -/
@[simp]
theorem hyperplaneEmbed_dotProduct_one {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] (i : I) (a : κ i → ℝ) :
    hyperplaneEmbed i a ⬝ᵥ (1 : (Σ j : I, κ j) → ℝ) = a ⬝ᵥ (1 : κ i → ℝ) := by
  simp only [dotProduct, Pi.one_apply, mul_one, Fintype.sum_sigma]
  exact (Finset.sum_eq_single i (fun j _ hij ↦ by simp [hij])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans (by simp)

/-- Distinct hyperplanes `𝒵_i` and `𝒵_j` (`i ≠ j`) are mutually orthogonal in `(Σ l, κ l) → ℝ`. -/
theorem hyperplaneEmbed_dotProduct_ne {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] {i j : I} (hij : i ≠ j)
    (a : κ i → ℝ) (b : κ j → ℝ) :
    hyperplaneEmbed i a ⬝ᵥ hyperplaneEmbed j b = 0 := by
  simp only [dotProduct, Fintype.sum_sigma]
  refine Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hli : l = i <;> simp [hli, hij]

/-- Right multiplication of an embedded block vector `hyperplaneEmbed i a` by a block-diagonal
matrix `Matrix.blockDiagonal' M` stays inside hyperplane `i`. -/
@[simp]
theorem hyperplaneEmbed_vecMul_blockDiagonal' {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] (M : ∀ i : I, Matrix (κ i) (κ i) ℝ)
    (i : I) (a : κ i → ℝ) :
    hyperplaneEmbed i a ᵥ* Matrix.blockDiagonal' M = hyperplaneEmbed i (a ᵥ* M i) := by
  ext ⟨j, k⟩
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_sigma]
  refine (Finset.sum_eq_single i (fun l _ hli ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hli])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
  by_cases hji : j = i
  · subst hji; simp [Matrix.blockDiagonal'_apply, Matrix.vecMul, dotProduct]
  · simp [Matrix.blockDiagonal'_apply, hji, Ne.symm hji]

/-- Residual sojourn survival on component `i` under block-diagonal evolution `blockDiagonal' Cdiag`
equals `rapResidualSurvival (Cdiag i) a h`. -/
theorem rapResidualSurvival_blockDiagonal' {I : Type*} [Fintype I] [DecidableEq I]
    {κ : I → Type*} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (Cdiag : ∀ i : I, Matrix (κ i) (κ i) ℝ) (i : I) (a : κ i → ℝ) (h : ℝ) :
    rapResidualSurvival (Matrix.blockDiagonal' Cdiag) (hyperplaneEmbed i a) h =
      rapResidualSurvival (Cdiag i) a h := by
  rw [rapResidualSurvival, ← Matrix.blockDiagonal'_smul, Matrix.exp_blockDiagonal',
    hyperplaneEmbed_vecMul_blockDiagonal', hyperplaneEmbed_dotProduct_one, rapResidualSurvival]
  congr 2
  open scoped Matrix.Norms.L2Operator in
  have hpow : ∀ m : ℕ, ((h • Cdiag) ^ m) i = (h • Cdiag i) ^ m := fun m ↦ by
    induction m <;> simp [pow_succ, *]
  exact (((Pi.hasSum.mp
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (h • Cdiag)) i).tsum_eq).symm.trans
    (tsum_congr fun n ↦ by
      simp only [NormedSpace.expSeries_apply_eq, Pi.smul_apply, hpow])).trans
    (congr_fun (NormedSpace.exp_eq_tsum (𝕂 := ℝ)) (h • Cdiag i)).symm

/-- Assembly of block submatrices `(B i j : Matrix (κ i) (μ j) ℝ)` into a single matrix
`Matrix (Σ i, κ i) (Σ j, μ j) ℝ`. -/
def hyperplaneBlockMatrix {I J : Type*} {κ : I → Type*} {μ : J → Type*}
    (B : ∀ i j, Matrix (κ i) (μ j) ℝ) : Matrix (Σ i, κ i) (Σ j, μ j) ℝ :=
  Matrix.of fun p q ↦ B p.1 q.1 p.2 q.2

/-- Entrywise evaluation of `hyperplaneBlockMatrix`. -/
@[simp, grind =]
theorem hyperplaneBlockMatrix_apply {I J : Type*} {κ : I → Type*} {μ : J → Type*}
    (B : ∀ i j, Matrix (κ i) (μ j) ℝ) (p : Σ i, κ i) (q : Σ j, μ j) :
    hyperplaneBlockMatrix B p q = B p.1 q.1 p.2 q.2 := by simp [hyperplaneBlockMatrix]

/-- Row sum of `hyperplaneBlockMatrix B *ᵥ 1` at block `(i, k)` equals
`∑ j, (B i j *ᵥ 1) k`. -/
theorem hyperplaneBlockMatrix_mulVec_one_apply {I J : Type*} [Fintype J]
    {κ : I → Type*} {μ : J → Type*} [∀ j, Fintype (μ j)]
    (B : ∀ i j, Matrix (κ i) (μ j) ℝ) (i : I) (k : κ i) :
    (hyperplaneBlockMatrix B *ᵥ (1 : (Σ j, μ j) → ℝ)) ⟨i, k⟩ =
      ∑ j : J, (B i j *ᵥ (1 : μ j → ℝ)) k := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sigma]

/-- Equivalence between blockwise hyperplane termination normalization
`∀ i, ∑ i', Cblocks i i' *ᵥ 1 + ∑ j, Dblocks i j *ᵥ 1 ≤ 0` and ambient matrix inequality
`hyperplaneBlockMatrix Cblocks *ᵥ 1 + hyperplaneBlockMatrix Dblocks *ᵥ 1 ≤ 0`. -/
theorem hyperplaneBlockMatrix_normalization_iff {I J : Type*} [Fintype I] [Fintype J]
    {κ : I → Type*} {μ : J → Type*} [∀ i, Fintype (κ i)] [∀ j, Fintype (μ j)]
    (Cblocks : ∀ i i', Matrix (κ i) (κ i') ℝ) (Dblocks : ∀ i j, Matrix (κ i) (μ j) ℝ) :
    hyperplaneBlockMatrix Cblocks *ᵥ (1 : (Σ i, κ i) → ℝ) +
        hyperplaneBlockMatrix Dblocks *ᵥ (1 : (Σ j, μ j) → ℝ) ≤ 0 ↔
      ∀ i : I, ∑ i' : I, Cblocks i i' *ᵥ (1 : κ i' → ℝ) +
        ∑ j : J, Dblocks i j *ᵥ (1 : μ j → ℝ) ≤ 0 :=
  ⟨fun h i k ↦ by simpa [hyperplaneBlockMatrix_mulVec_one_apply, Finset.sum_apply] using h ⟨i, k⟩,
   fun h ⟨i, k⟩ ↦ by simpa [hyperplaneBlockMatrix_mulVec_one_apply, Finset.sum_apply] using h i k⟩

/-- Within-region block `C_{ii'}^k` in Example 4.2 (`ex:ME_renewal`): `S_i^k` on the diagonal
`i = i'` and `p_{ii'}^{kk} (-S_i^k 1) α_{i'}^k` off the diagonal `i ≠ i'`. -/
def meRenewalCBlocks {I : Type*} [DecidableEq I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (α : ∀ i, κ i → ℝ) (S : ∀ i, Matrix (κ i) (κ i) ℝ) (pSame : I → I → ℝ) (i i' : I) :
    Matrix (κ i) (κ i') ℝ :=
  if h : i = i' then h ▸ S i
  else pSame i i' • Matrix.vecMulVec (-(S i *ᵥ (1 : κ i → ℝ))) (α i')

/-- Diagonal block evaluation `meRenewalCBlocks α S pSame i i = S i`. -/
@[simp]
theorem meRenewalCBlocks_self {I : Type*} [DecidableEq I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (α : ∀ i, κ i → ℝ) (S : ∀ i, Matrix (κ i) (κ i) ℝ) (pSame : I → I → ℝ) (i : I) :
    meRenewalCBlocks α S pSame i i = S i := by simp [meRenewalCBlocks]

/-- Off-diagonal block evaluation `meRenewalCBlocks α S pSame i i'` for `i ≠ i'`. -/
@[simp]
theorem meRenewalCBlocks_ne {I : Type*} [DecidableEq I] {κ : I → Type*} [∀ i, Fintype (κ i)]
    (α : ∀ i, κ i → ℝ) (S : ∀ i, Matrix (κ i) (κ i) ℝ) (pSame : I → I → ℝ)
    {i i' : I} (h : i ≠ i') :
    meRenewalCBlocks α S pSame i i' =
      pSame i i' • Matrix.vecMulVec (-(S i *ᵥ (1 : κ i → ℝ))) (α i') := by
  simp [meRenewalCBlocks, h]

/-- Cross-region block `D_{ij}^{kℓ} = p_{ij}^{kℓ} (-S_i^k 1) α_j^ℓ` in Example 4.2. -/
def meRenewalDBlocks {I J : Type*} {κ : I → Type*} {μ : J → Type*} [∀ i, Fintype (κ i)]
    (α' : ∀ j, μ j → ℝ) (S : ∀ i, Matrix (κ i) (κ i) ℝ) (pCross : I → J → ℝ) (i : I) (j : J) :
    Matrix (κ i) (μ j) ℝ :=
  pCross i j • Matrix.vecMulVec (-(S i *ᵥ (1 : κ i → ℝ))) (α' j)

/-- Entrywise evaluation of `meRenewalDBlocks`. -/
@[simp, grind =]
theorem meRenewalDBlocks_apply {I J : Type*} {κ : I → Type*} {μ : J → Type*}
    [∀ i, Fintype (κ i)] (α' : ∀ j, μ j → ℝ) (S : ∀ i, Matrix (κ i) (κ i) ℝ)
    (pCross : I → J → ℝ) (i : I) (j : J) (r : κ i) (c : μ j) :
    meRenewalDBlocks α' S pCross i j r c =
      pCross i j * ((-(S i *ᵥ (1 : κ i → ℝ))) r * α' j c) := by
  simp [meRenewalDBlocks, Matrix.vecMulVec_apply]

/-- **Example 4.2 termination intensity identity**: for any matrix-exponential renewal
parameters with `α_i ⬝ᵥ 1 = 1` and `α'_j ⬝ᵥ 1 = 1`, the termination intensity vector from
hyperplane `𝒵_i` equals `(-S_i *ᵥ 1) * (1 - ∑_{i' ≠ i} p_{ii'} - ∑_j p_{ij})`. -/
theorem meRenewal_terminationIntensity_apply {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {κ : I → Type*} {μ : J → Type*} [∀ i, Fintype (κ i)] [∀ j, Fintype (μ j)]
    (α : ∀ i, κ i → ℝ) (α' : ∀ j, μ j → ℝ)
    (hα : ∀ i, α i ⬝ᵥ (1 : κ i → ℝ) = 1) (hα' : ∀ j, α' j ⬝ᵥ (1 : μ j → ℝ) = 1)
    (S : ∀ i, Matrix (κ i) (κ i) ℝ) (pSame : I → I → ℝ) (pCross : I → J → ℝ)
    (i : I) (k : κ i) :
    -(hyperplaneBlockMatrix (meRenewalCBlocks α S pSame) *ᵥ (1 : (Σ i', κ i') → ℝ) +
        hyperplaneBlockMatrix (meRenewalDBlocks α' S pCross) *ᵥ (1 : (Σ j, μ j) → ℝ)) ⟨i, k⟩ =
      (-(S i *ᵥ (1 : κ i → ℝ))) k *
        (1 - ∑ i' ∈ Finset.univ.erase i, pSame i i' - ∑ j : J, pCross i j) := by
  simp only [Pi.neg_apply, Pi.add_apply, hyperplaneBlockMatrix_mulVec_one_apply]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), meRenewalCBlocks_self]
  have h1 : ∑ i' ∈ Finset.univ.erase i, (meRenewalCBlocks α S pSame i i' *ᵥ (1 : κ i' → ℝ)) k =
      (-(S i *ᵥ (1 : κ i → ℝ))) k * ∑ i' ∈ Finset.univ.erase i, pSame i i' := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [meRenewalCBlocks_ne α S pSame (Ne.symm (Finset.ne_of_mem_erase hi')),
      Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]; simp [hα i', mul_comm]
  have h2 : ∑ j : J, (meRenewalDBlocks α' S pCross i j *ᵥ (1 : μ j → ℝ)) k =
      (-(S i *ᵥ (1 : κ i → ℝ))) k * ∑ j : J, pCross i j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [meRenewalDBlocks, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]; simp [hα' j, mul_comm]
  rw [h1, h2]; simp only [Pi.neg_apply]; ring

private lemma meRenewal_region_nonpos {I' J' : Type*} [Fintype I'] [DecidableEq I'] [Fintype J']
    {κ' : I' → Type*} {μ' : J' → Type*} [∀ i, Fintype (κ' i)] [∀ j, Fintype (μ' j)]
    (α' : ∀ i, κ' i → ℝ) (β' : ∀ j, μ' j → ℝ)
    (hα' : ∀ i, α' i ⬝ᵥ (1 : κ' i → ℝ) = 1) (hβ' : ∀ j, β' j ⬝ᵥ (1 : μ' j → ℝ) = 1)
    (S' : ∀ i, Matrix (κ' i) (κ' i) ℝ) (pS : I' → I' → ℝ) (pC : I' → J' → ℝ)
    (hcond : ∀ i : I',
      (0 ≤ -(S' i *ᵥ (1 : κ' i → ℝ)) ∧
        ∑ i' ∈ Finset.univ.erase i, pS i i' + ∑ j : J', pC i j ≤ 1) ∨
      ∑ i' ∈ Finset.univ.erase i, pS i i' + ∑ j : J', pC i j = 1) :
    hyperplaneBlockMatrix (meRenewalCBlocks α' S' pS) *ᵥ (1 : (Σ i, κ' i) → ℝ) +
      hyperplaneBlockMatrix (meRenewalDBlocks β' S' pC) *ᵥ (1 : (Σ j, μ' j) → ℝ) ≤ 0 := by
  intro ⟨i, k⟩
  have hid := meRenewal_terminationIntensity_apply α' β' hα' hβ' S' pS pC i k
  simp only [Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hid ⊢
  rcases hcond i with ⟨hS, hp⟩ | hp
  · have hprod := mul_nonneg (hS k)
      (show 0 ≤ 1 - ∑ i' ∈ Finset.univ.erase i, pS i i' - ∑ j, pC i j by linarith)
    simp only [Pi.neg_apply] at hprod; linarith
  · have hz : 1 - ∑ i' ∈ Finset.univ.erase i, pS i i' - ∑ j, pC i j = 0 := by linarith
    rw [hz, mul_zero] at hid; linarith

/-- Sufficient condition for `IsTerminatingTwoSpaceRAP` in Example 4.2 (`ex:ME_renewal`),
allowing non-phase-type ME drain blocks whenever their row-sum exit probability equals `1`. -/
theorem isTerminatingTwoSpaceRAP_meRenewal {Ipos Ineg : Type*}
    [Fintype Ipos] [DecidableEq Ipos] [Fintype Ineg] [DecidableEq Ineg]
    {κPos : Ipos → Type*} {κNeg : Ineg → Type*}
    [∀ i, Fintype (κPos i)] [∀ j, Fintype (κNeg j)]
    (αPos : ∀ i, κPos i → ℝ) (αNeg : ∀ j, κNeg j → ℝ)
    (hαPos : ∀ i, αPos i ⬝ᵥ (1 : κPos i → ℝ) = 1)
    (hαNeg : ∀ j, αNeg j ⬝ᵥ (1 : κNeg j → ℝ) = 1)
    (Spos : ∀ i, Matrix (κPos i) (κPos i) ℝ) (Sneg : ∀ j, Matrix (κNeg j) (κNeg j) ℝ)
    (pPosPos : Ipos → Ipos → ℝ) (pPosNeg : Ipos → Ineg → ℝ)
    (pNegNeg : Ineg → Ineg → ℝ) (pNegPos : Ineg → Ipos → ℝ)
    (hpos : ∀ i : Ipos,
      (0 ≤ -(Spos i *ᵥ (1 : κPos i → ℝ)) ∧
        ∑ i' ∈ Finset.univ.erase i, pPosPos i i' + ∑ j : Ineg, pPosNeg i j ≤ 1) ∨
      ∑ i' ∈ Finset.univ.erase i, pPosPos i i' + ∑ j : Ineg, pPosNeg i j = 1)
    (hneg : ∀ j : Ineg,
      (0 ≤ -(Sneg j *ᵥ (1 : κNeg j → ℝ)) ∧
        ∑ j' ∈ Finset.univ.erase j, pNegNeg j j' + ∑ i : Ipos, pNegPos j i ≤ 1) ∨
      ∑ j' ∈ Finset.univ.erase j, pNegNeg j j' + ∑ i : Ipos, pNegPos j i = 1) :
    IsTerminatingTwoSpaceRAP
      (hyperplaneBlockMatrix (meRenewalCBlocks αPos Spos pPosPos))
      (hyperplaneBlockMatrix (meRenewalCBlocks αNeg Sneg pNegNeg))
      (hyperplaneBlockMatrix (meRenewalDBlocks αNeg Spos pPosNeg))
      (hyperplaneBlockMatrix (meRenewalDBlocks αPos Sneg pNegPos)) :=
  ⟨meRenewal_region_nonpos αPos αNeg hαPos hαNeg Spos pPosPos pPosNeg hpos,
    meRenewal_region_nonpos αNeg αPos hαNeg hαPos Sneg pNegNeg pNegPos hneg⟩

end TwoSpaceAndHyperplaneOrbit

/-! ### 3. Sylvester Recurrence and Nonsymmetric Algebraic Riccati Equation -/

section SylvesterAndRiccati

/-- Linear Sylvester operator `X ↦ Cpos * X + X * Cneg` for a two-space RAP (`eq:psi_sylvester`). -/
def sylvesterOp {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (Cneg : Matrix κNeg κNeg ℝ) (X : Matrix κPos κNeg ℝ) :
    Matrix κPos κNeg ℝ :=
  Cpos * X + X * Cneg

/-- Entrywise evaluation of `sylvesterOp`. -/
@[simp, grind =]
theorem sylvesterOp_apply {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (Cneg : Matrix κNeg κNeg ℝ) (X : Matrix κPos κNeg ℝ)
    (i : κPos) (j : κNeg) :
    sylvesterOp Cpos Cneg X i j = (Cpos * X + X * Cneg) i j := by simp [sylvesterOp]

/-- Nonsymmetric algebraic Riccati equation `Cpos * Ψ + Ψ * Cneg = -DposNeg - Ψ * DnegPos * Ψ`
(`eq:riccati`). -/
def IsRiccatiSolution {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (Cneg : Matrix κNeg κNeg ℝ)
    (DposNeg : Matrix κPos κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ)
    (Ψ : Matrix κPos κNeg ℝ) : Prop :=
  sylvesterOp Cpos Cneg Ψ = -DposNeg - Ψ * DnegPos * Ψ

/-- Characterization of `IsRiccatiSolution`. -/
@[simp, grind =]
theorem isRiccatiSolution_iff {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    {Cpos : Matrix κPos κPos ℝ} {Cneg : Matrix κNeg κNeg ℝ}
    {DposNeg : Matrix κPos κNeg ℝ} {DnegPos : Matrix κNeg κPos ℝ}
    {Ψ : Matrix κPos κNeg ℝ} :
    IsRiccatiSolution Cpos Cneg DposNeg DnegPos Ψ ↔
      Cpos * Ψ + Ψ * Cneg = -DposNeg - Ψ * DnegPos * Ψ := Iff.rfl

/-- Sylvester matrix recurrence `Ψseq 0 = 0` and
`Cpos * Ψseq (n + 1) + Ψseq (n + 1) * Cneg = -DposNeg - Ψseq n * DnegPos * Ψseq n`
(`eq:psi_sylvester`). -/
def IsSylvesterSeq {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    (Cpos : Matrix κPos κPos ℝ) (Cneg : Matrix κNeg κNeg ℝ)
    (DposNeg : Matrix κPos κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ)
    (Ψseq : ℕ → Matrix κPos κNeg ℝ) : Prop :=
  Ψseq 0 = 0 ∧
    ∀ n : ℕ, sylvesterOp Cpos Cneg (Ψseq (n + 1)) = -DposNeg - Ψseq n * DnegPos * Ψseq n

/-- Characterization of `IsSylvesterSeq`. -/
@[simp, grind =]
theorem isSylvesterSeq_iff {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    {Cpos : Matrix κPos κPos ℝ} {Cneg : Matrix κNeg κNeg ℝ}
    {DposNeg : Matrix κPos κNeg ℝ} {DnegPos : Matrix κNeg κPos ℝ}
    {Ψseq : ℕ → Matrix κPos κNeg ℝ} :
    IsSylvesterSeq Cpos Cneg DposNeg DnegPos Ψseq ↔
      Ψseq 0 = 0 ∧
        ∀ n : ℕ,
          Cpos * Ψseq (n + 1) + Ψseq (n + 1) * Cneg = -DposNeg - Ψseq n * DnegPos * Ψseq n :=
  Iff.rfl

/-- Generator `G = Cneg + DnegPos * Ψ` of the downward record process (`eq:O_x_formula_minus`). -/
def downwardRecordGenerator {κPos κNeg : Type*} [Fintype κPos]
    (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) (Ψ : Matrix κPos κNeg ℝ) :
    Matrix κNeg κNeg ℝ :=
  Cneg + DnegPos * Ψ

/-- Entrywise evaluation of `downwardRecordGenerator`. -/
@[simp, grind =]
theorem downwardRecordGenerator_apply {κPos κNeg : Type*} [Fintype κPos]
    (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ) (Ψ : Matrix κPos κNeg ℝ)
    (i j : κNeg) :
    downwardRecordGenerator Cneg DnegPos Ψ i j = (Cneg + DnegPos * Ψ) i j := by
  simp [downwardRecordGenerator]

/-- Expected downward-record orbit vector `β ᵥ* exp (x • G)` starting from `β ∈ 𝒵⁻`
(`eq:O_x_formula_minus`). -/
noncomputable def downwardRecordMeanMinus {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    [DecidableEq κNeg] (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ)
    (Ψ : Matrix κPos κNeg ℝ) (β : κNeg → ℝ) (x : ℝ) : κNeg → ℝ :=
  β ᵥ* NormedSpace.exp (x • downwardRecordGenerator Cneg DnegPos Ψ)

/-- Expected downward-record orbit vector `α ᵥ* Ψ ᵥ* exp (x • G)` starting from `α ∈ 𝒵⁺`
(`eq:O_x_formula`). -/
noncomputable def downwardRecordMeanPlus {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    [DecidableEq κNeg] (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ)
    (Ψ : Matrix κPos κNeg ℝ) (α : κPos → ℝ) (x : ℝ) : κNeg → ℝ :=
  (α ᵥ* Ψ) ᵥ* NormedSpace.exp (x • downwardRecordGenerator Cneg DnegPos Ψ)

/-- Factorization `downwardRecordMeanPlus ... α x = downwardRecordMeanMinus ... (α ᵥ* Ψ) x`. -/
theorem downwardRecordMeanPlus_eq_meanMinus {κPos κNeg : Type*} [Fintype κPos] [Fintype κNeg]
    [DecidableEq κNeg] (Cneg : Matrix κNeg κNeg ℝ) (DnegPos : Matrix κNeg κPos ℝ)
    (Ψ : Matrix κPos κNeg ℝ) (α : κPos → ℝ) (x : ℝ) :
    downwardRecordMeanPlus Cneg DnegPos Ψ α x =
      downwardRecordMeanMinus Cneg DnegPos Ψ (α ᵥ* Ψ) x := by
  simp [downwardRecordMeanPlus, downwardRecordMeanMinus]

/-- Any convergent Sylvester sequence `Ψseq → Ψ` solves the nonsymmetric algebraic Riccati
equation `IsRiccatiSolution Cpos Cneg DposNeg DnegPos Ψ` (`eq:riccati`). -/
theorem IsSylvesterSeq.tendsto_isRiccatiSolution {κPos κNeg : Type*}
    [Fintype κPos] [Fintype κNeg] {Cpos : Matrix κPos κPos ℝ} {Cneg : Matrix κNeg κNeg ℝ}
    {DposNeg : Matrix κPos κNeg ℝ} {DnegPos : Matrix κNeg κPos ℝ}
    {Ψseq : ℕ → Matrix κPos κNeg ℝ} {Ψ : Matrix κPos κNeg ℝ}
    (hseq : IsSylvesterSeq Cpos Cneg DposNeg DnegPos Ψseq)
    (hlim : Filter.Tendsto Ψseq Filter.atTop (nhds Ψ)) :
    IsRiccatiSolution Cpos Cneg DposNeg DnegPos Ψ := by
  rw [isRiccatiSolution_iff]
  ext i j
  have hcl : Continuous fun X : Matrix κPos κNeg ℝ ↦ (Cpos * X + X * Cneg) i j := by
    simp only [Matrix.add_apply, Matrix.mul_apply]; fun_prop
  have hcr : Continuous fun X : Matrix κPos κNeg ℝ ↦ (-DposNeg - X * DnegPos * X) i j := by
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply]; fun_prop
  have hlhs : Filter.Tendsto (fun n ↦ (Cpos * Ψseq (n + 1) + Ψseq (n + 1) * Cneg) i j)
      Filter.atTop (nhds ((Cpos * Ψ + Ψ * Cneg) i j)) :=
    (hcl.tendsto Ψ).comp (hlim.comp (Filter.tendsto_add_atTop_nat 1))
  rw [show (fun n ↦ (Cpos * Ψseq (n + 1) + Ψseq (n + 1) * Cneg) i j) =
      (fun n ↦ (-DposNeg - Ψseq n * DnegPos * Ψseq n) i j) from
    funext fun n ↦ congr_fun (congr_fun (hseq.2 n) i) j] at hlhs
  exact tendsto_nhds_unique hlhs ((hcr.tendsto Ψ).comp hlim)

/-- Single Sylvester update step for 1D positive space `κPos = Unit` with `Cpos = (-c) • 1`. -/
noncomputable def unitSylvesterStep {κNeg : Type*} [Fintype κNeg] [DecidableEq κNeg]
    (c : ℝ) (Cneg : Matrix κNeg κNeg ℝ) (DposNeg : Matrix Unit κNeg ℝ)
    (DnegPos : Matrix κNeg Unit ℝ) (X : Matrix Unit κNeg ℝ) : Matrix Unit κNeg ℝ :=
  (DposNeg + X * DnegPos * X) * (c • (1 : Matrix κNeg κNeg ℝ) - Cneg)⁻¹

/-- Explicit unique Sylvester sequence for `κPos = Unit` with `Cpos = (-c) • 1`. -/
noncomputable def unitSylvesterIter {κNeg : Type*} [Fintype κNeg] [DecidableEq κNeg]
    (c : ℝ) (Cneg : Matrix κNeg κNeg ℝ) (DposNeg : Matrix Unit κNeg ℝ)
    (DnegPos : Matrix κNeg Unit ℝ) : ℕ → Matrix Unit κNeg ℝ
  | 0 => 0
  | n + 1 => unitSylvesterStep c Cneg DposNeg DnegPos (unitSylvesterIter c Cneg DposNeg DnegPos n)

private theorem unit_sylvesterOp_eq_iff {κNeg : Type*} [Fintype κNeg] [DecidableEq κNeg]
    {c : ℝ} {Cneg : Matrix κNeg κNeg ℝ} (hU : IsUnit (c • (1 : Matrix κNeg κNeg ℝ) - Cneg))
    (X R : Matrix Unit κNeg ℝ) :
    sylvesterOp ((-c) • (1 : Matrix Unit Unit ℝ)) Cneg X = -R ↔
      X = R * (c • (1 : Matrix κNeg κNeg ℝ) - Cneg)⁻¹ := by
  have hlin : sylvesterOp ((-c) • (1 : Matrix Unit Unit ℝ)) Cneg X =
      -(X * (c • (1 : Matrix κNeg κNeg ℝ) - Cneg)) := by
    simp [sylvesterOp, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul]; abel
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [hlin, neg_inj]
  exact ⟨fun h ↦ by rw [← h, Matrix.mul_nonsing_inv_cancel_right _ _ hdet],
    fun h ↦ by rw [h, Matrix.nonsing_inv_mul_cancel_right _ _ hdet]⟩

/-- When `κPos = Unit` and `c • 1 - Cneg` is a unit, `IsSylvesterSeq` uniquely determines
`Ψseq = unitSylvesterIter c Cneg DposNeg DnegPos`. -/
theorem isSylvesterSeq_unit_iff {κNeg : Type*} [Fintype κNeg] [DecidableEq κNeg]
    {c : ℝ} {Cneg : Matrix κNeg κNeg ℝ} (hU : IsUnit (c • (1 : Matrix κNeg κNeg ℝ) - Cneg))
    (DposNeg : Matrix Unit κNeg ℝ) (DnegPos : Matrix κNeg Unit ℝ)
    (Ψseq : ℕ → Matrix Unit κNeg ℝ) :
    IsSylvesterSeq ((-c) • (1 : Matrix Unit Unit ℝ)) Cneg DposNeg DnegPos Ψseq ↔
      Ψseq = unitSylvesterIter c Cneg DposNeg DnegPos := by
  constructor
  · intro ⟨h0, hstep⟩; funext n
    induction n with
    | zero => simp [h0, unitSylvesterIter]
    | succ n ih =>
      have hn : sylvesterOp ((-c) • (1 : Matrix Unit Unit ℝ)) Cneg (Ψseq (n + 1)) =
          -(DposNeg + Ψseq n * DnegPos * Ψseq n) := by rw [hstep n]; abel
      rw [(unit_sylvesterOp_eq_iff hU _ _).mp hn, ih]; rfl
  · rintro rfl
    refine ⟨rfl, fun n ↦ ?_⟩
    rw [(unit_sylvesterOp_eq_iff hU (unitSylvesterIter c Cneg DposNeg DnegPos (n + 1))
      (DposNeg + unitSylvesterIter c Cneg DposNeg DnegPos n * DnegPos *
        unitSylvesterIter c Cneg DposNeg DnegPos n)).mpr rfl]
    abel

/-- Fixed-point characterization of `IsRiccatiSolution` when `κPos = Unit` and `c • 1 - Cneg`
is a unit. -/
theorem isRiccatiSolution_unit_iff {κNeg : Type*} [Fintype κNeg] [DecidableEq κNeg]
    {c : ℝ} {Cneg : Matrix κNeg κNeg ℝ} (hU : IsUnit (c • (1 : Matrix κNeg κNeg ℝ) - Cneg))
    (DposNeg : Matrix Unit κNeg ℝ) (DnegPos : Matrix κNeg Unit ℝ) (Ψ : Matrix Unit κNeg ℝ) :
    IsRiccatiSolution ((-c) • (1 : Matrix Unit Unit ℝ)) Cneg DposNeg DnegPos Ψ ↔
      Ψ = unitSylvesterStep c Cneg DposNeg DnegPos Ψ := by
  rw [IsRiccatiSolution, show -DposNeg - Ψ * DnegPos * Ψ = -(DposNeg + Ψ * DnegPos * Ψ) by abel]
  exact unit_sylvesterOp_eq_iff hU Ψ (DposNeg + Ψ * DnegPos * Ψ)

end SylvesterAndRiccati

/-! ### 4. Bounded Variation RAP Specialization (`σ = 0`, `d > 0`) -/

section BoundedVariationRAP

/-- Scalar positive-space rate matrix `C⁺ = -((λ + q) / d)` in `(5.2)` (`eq:params_bv_plus`). -/
noncomputable def bvCPlus (d lam q : ℝ) : Matrix Unit Unit ℝ :=
  (-((lam + q) / d)) • (1 : Matrix Unit Unit ℝ)

/-- Cross-jump matrix `D⁺⁻ = (λ / d) α` in `(5.2)` (`eq:params_bv_plus`). -/
noncomputable def bvDPlusMinus {ι : Type*} (d lam : ℝ) (α : ι → ℝ) : Matrix Unit ι ℝ :=
  Matrix.of fun _ j ↦ (lam / d) * α j

/-- Return-jump matrix `D⁻⁺ = t := -T 1` in `(5.2)` (`eq:params_bv_plus`). -/
def bvDMinusPlus {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) : Matrix ι Unit ℝ :=
  Matrix.of fun i _ ↦ (-(T *ᵥ (1 : ι → ℝ))) i

/-- Downward-record generator `G = T + t ψ` in Theorem 2.2 (`teoScaleFnBV`). -/
def bvGenerator {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (ψ : ι → ℝ) : Matrix ι ι ℝ :=
  T + Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) ψ

/-- Termination normalization `IsTerminatingTwoSpaceRAP` holds for the bounded-variation RAP
embedding `(5.2)` whenever `0 < d`, `0 ≤ λ`, `0 ≤ q`, and `α ⬝ᵥ 1 = 1` (unconditionally in `T`,
since `T *ᵥ 1 + bvDMinusPlus T *ᵥ 1 = 0`). -/
theorem isTerminatingTwoSpaceRAP_bv {ι : Type*} [Fintype ι]
    {d lam q : ℝ} (hd : 0 < d) (hq : 0 ≤ q)
    {α : ι → ℝ} (hα : α ⬝ᵥ (1 : ι → ℝ) = 1) (T : Matrix ι ι ℝ) :
    IsTerminatingTwoSpaceRAP (bvCPlus d lam q) T (bvDPlusMinus d lam α) (bvDMinusPlus T) := by
  refine ⟨fun _ ↦ ?_, fun i ↦ ?_⟩
  · have hαsum : ∑ j : ι, α j = 1 := by simpa [dotProduct] using hα
    have hsum : (bvCPlus d lam q *ᵥ (1 : Unit → ℝ) + bvDPlusMinus d lam α *ᵥ (1 : ι → ℝ)) () =
        -(q / d) := by
      simp only [Pi.add_apply, bvCPlus, bvDPlusMinus, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, Pi.one_apply, mul_one, Fintype.univ_punit,
        Finset.sum_singleton, smul_eq_mul, Matrix.of_apply, ← Finset.mul_sum, hαsum]
      field_simp [hd.ne']; ring
    rw [hsum, Pi.zero_apply]; exact neg_nonpos.mpr (div_nonneg hq hd.le)
  · simp [Pi.add_apply, bvDMinusPlus, Matrix.mulVec, dotProduct]

/-- Recursive vector sequence `ψ_n` in `(2.12)` (`eq:iteration_bv1`). -/
noncomputable def bvPsiIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | n + 1 =>
    let ψ := bvPsiIter d lam q α T n
    (((lam / d) • α + (ψ ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) • ψ) ᵥ*
      (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)⁻¹)

/-- Equivalence between the Sylvester sequence `eq:psi_sylvester` for `(5.2)` and the explicit
vector recursion `(2.12)` (`eq:iteration_bv1`). -/
theorem isSylvesterSeq_bv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d lam q : ℝ} (hd : d ≠ 0) (α : ι → ℝ) (T : Matrix ι ι ℝ)
    (hU : IsUnit (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T))
    (Ψseq : ℕ → Matrix Unit ι ℝ) :
    IsSylvesterSeq (bvCPlus d lam q) T (bvDPlusMinus d lam α) (bvDMinusPlus T) Ψseq ↔
      ∀ n : ℕ, Ψseq n = Matrix.of fun _ j ↦ bvPsiIter d lam q α T n j := by
  have _ := hd
  have hstep : ∀ ψ : ι → ℝ,
      unitSylvesterStep ((lam + q) / d) T (bvDPlusMinus d lam α) (bvDMinusPlus T)
          (Matrix.of fun _ j ↦ ψ j) =
        Matrix.of fun _ j ↦
          (((lam / d) • α + (ψ ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) • ψ) ᵥ*
            (((lam + q) / d) • (1 : Matrix ι ι ℝ) - T)⁻¹) j := by
    intro ψ; ext _ j
    simp [unitSylvesterStep, bvDPlusMinus, bvDMinusPlus, Matrix.mul_apply, Matrix.vecMul,
      dotProduct, Finset.sum_mul, mul_assoc]
  rw [bvCPlus, isSylvesterSeq_unit_iff hU]
  constructor
  · rintro rfl n; induction n with
    | zero => ext _ j; simp [unitSylvesterIter, bvPsiIter]
    | succ n ih => dsimp only [unitSylvesterIter, bvPsiIter]; rw [ih, hstep]
  · intro h; funext n; induction n with
    | zero => rw [h 0]; ext _ j; simp [unitSylvesterIter, bvPsiIter]
    | succ n ih => rw [h (n + 1)]; dsimp only [unitSylvesterIter, bvPsiIter]; rw [← ih, h n, hstep]

/-- Equivalence between `IsRiccatiSolution` for `(5.2)` and `(2.11)` (`eq:Psi_bv`):
`ψ ᵥ* ((λ + q) • 1 - d • T - d • t ψ) = λ • α`. -/
theorem isRiccatiSolution_bv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d lam q : ℝ} (hd : d ≠ 0) (α : ι → ℝ) (T : Matrix ι ι ℝ) (ψ : ι → ℝ) :
    IsRiccatiSolution (bvCPlus d lam q) T (bvDPlusMinus d lam α) (bvDMinusPlus T)
        (Matrix.of fun (_ : Unit) j ↦ ψ j) ↔
      ψ ᵥ* ((lam + q) • (1 : Matrix ι ι ℝ) - d • T -
        d • Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) ψ) = lam • α := by
  rw [isRiccatiSolution_iff, ← sub_eq_zero]
  have hdiff : ∀ j : ι,
      (((bvCPlus d lam q * Matrix.of fun (_ : Unit) j ↦ ψ j) +
        (Matrix.of fun (_ : Unit) j ↦ ψ j) * T) -
        (-bvDPlusMinus d lam α -
          (Matrix.of fun (_ : Unit) j ↦ ψ j) * bvDMinusPlus T *
            Matrix.of fun (_ : Unit) j ↦ ψ j)) () j =
      -(1 / d) * ((ψ ᵥ* ((lam + q) • (1 : Matrix ι ι ℝ) - d • T -
        d • Matrix.vecMulVec (-(T *ᵥ (1 : ι → ℝ))) ψ)) j - (lam • α) j) := by
    intro j
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_smul,
      Matrix.vecMul_smul, Matrix.vecMul_one]
    simp only [bvCPlus, bvDPlusMinus, bvDMinusPlus, Matrix.sub_apply, Matrix.add_apply,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, Fintype.univ_punit,
      Finset.sum_singleton, ↓reduceIte, mul_one, Matrix.of_apply, Matrix.vecMul, dotProduct,
      Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hsum2 : (∑ i : ι, ψ i * ((-(T *ᵥ (1 : ι → ℝ))) i * ψ j)) =
        ψ j * ∑ i : ι, ψ i * (-(T *ᵥ (1 : ι → ℝ))) i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum2]; field_simp [hd]; ring
  constructor
  · intro h; ext j
    have hj := congr_fun (congr_fun h ()) j
    rw [Matrix.zero_apply, hdiff, mul_eq_zero, neg_eq_zero, one_div, inv_eq_zero] at hj
    exact sub_eq_zero.mp (hj.resolve_left hd)
  · intro h; ext _ j; rw [Matrix.zero_apply, hdiff, congr_fun h j, sub_self, mul_zero]

/-- Identification `downwardRecordGenerator T (bvDMinusPlus T) Ψ = bvGenerator T ψ`. -/
theorem bvDownwardRecordGenerator_eq {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (ψ : ι → ℝ) :
    downwardRecordGenerator T (bvDMinusPlus T) (Matrix.of fun _ j ↦ ψ j) = bvGenerator T ψ := by
  ext i j; simp [downwardRecordGenerator, bvGenerator, bvDMinusPlus, Matrix.mul_apply,
    Matrix.vecMulVec_apply]

end BoundedVariationRAP

/-! ### 5. Unbounded Variation RAP Specialization (`σ > 0`) and Ivanovs Equivalence -/

section UnboundedVariationRAP

/-- Downward Wiener–Hopf parameter `ω_{λ+q} = (√(d² + 2 σ² (λ + q)) + d) / σ²`
(`eq:wiener_hopf_factors`). -/
noncomputable def whOmega (sigma d lam q : ℝ) : ℝ :=
  (Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) + d) / sigma ^ 2

/-- Upward Wiener–Hopf parameter `η_{λ+q} = (√(d² + 2 σ² (λ + q)) - d) / σ²`
(`eq:wiener_hopf_factors`). -/
noncomputable def whEta (sigma d lam q : ℝ) : ℝ :=
  (Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) - d) / sigma ^ 2

/-- Wiener–Hopf difference identity `ω_{λ+q} - η_{λ+q} = 2 d / σ²` (`eq:wh_identities`). -/
theorem whOmega_sub_whEta {sigma : ℝ} (hσ : sigma ≠ 0) (d lam q : ℝ) :
    whOmega sigma d lam q - whEta sigma d lam q = 2 * d / sigma ^ 2 := by
  simp only [whOmega, whEta]; field_simp [hσ]; ring

/-- Wiener–Hopf sum identity `ω_{λ+q} + η_{λ+q} = 2 √(d² + 2 σ² (λ + q)) / σ²`
(`eq:wh_identities`). -/
theorem whOmega_add_whEta {sigma : ℝ} (hσ : sigma ≠ 0) (d lam q : ℝ) :
    whOmega sigma d lam q + whEta sigma d lam q =
      2 * Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) / sigma ^ 2 := by
  simp only [whOmega, whEta]; field_simp [hσ]; ring

/-- Wiener–Hopf product identity `ω_{λ+q} η_{λ+q} = 2 (λ + q) / σ²` (`eq:wh_identities`). -/
theorem whOmega_mul_whEta {sigma d lam q : ℝ} (hσ : sigma ≠ 0) (hlq : 0 ≤ lam + q) :
    whOmega sigma d lam q * whEta sigma d lam q = 2 * (lam + q) / sigma ^ 2 := by
  have hdisc : 0 ≤ d ^ 2 + 2 * sigma ^ 2 * (lam + q) := by positivity
  simp only [whOmega, whEta]
  rw [div_mul_div_comm, ← sq_sub_sq, Real.sq_sqrt hdisc]; field_simp [hσ]; ring

/-- Positivity of `ω_{λ+q}` and `η_{λ+q}` when `σ ≠ 0` and `λ + q > 0`. -/
theorem whOmega_pos_and_whEta_pos {sigma d lam q : ℝ} (hσ : sigma ≠ 0) (hlq : 0 < lam + q) :
    0 < whOmega sigma d lam q ∧ 0 < whEta sigma d lam q := by
  have hσ2 : 0 < sigma ^ 2 := sq_pos_of_ne_zero hσ
  have hlt : |d| < Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith [mul_pos hσ2 hlq])
  rcases abs_lt.mp hlt with ⟨h1, h2⟩
  exact ⟨div_pos (by linarith) hσ2, div_pos (by linarith) hσ2⟩

/-- Scalar positive-space matrix `C⁺ = -η_{λ+q}` in `(5.8)` (`eq:params_ubv`). -/
def uvCPlus (eta : ℝ) : Matrix Unit Unit ℝ :=
  (-eta) • (1 : Matrix Unit Unit ℝ)

/-- Block negative-space matrix `C⁻ = [[-ω, 0], [t, T]]` on `Unit ⊕ ι` in `(5.8)`
(`eq:params_ubv`). -/
def uvCMinus {ι : Type*} [Fintype ι] (omega : ℝ) (T : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ -omega) 0 (Matrix.of fun i _ ↦ (-(T *ᵥ (1 : ι → ℝ))) i) T

/-- Block cross-jump matrix `D⁺⁻ = (0, η (λ / (λ + q)) α)` in `(5.9)` (`eq:params_ubv1`). -/
noncomputable def uvDPlusMinus {ι : Type*} (eta lam q : ℝ) (α : ι → ℝ) :
    Matrix Unit (Unit ⊕ ι) ℝ :=
  Matrix.fromCols 0 (Matrix.of fun _ j ↦ eta * (lam / (lam + q)) * α j)

/-- Block return-jump matrix `D⁻⁺ = [[ω], [0]]` in `(5.9)` (`eq:params_ubv1`). -/
def uvDMinusPlus {ι : Type*} (omega : ℝ) : Matrix (Unit ⊕ ι) Unit ℝ :=
  Matrix.fromRows (Matrix.of fun _ _ ↦ omega) 0

/-- Recovery of `Ψ = (1 / ω) ((ω - a), b)` from `(a, b)` in `(2.14)` (`eq:Psi_from_ab`). -/
noncomputable def uvPsiFromAB {ι : Type*} (omega a : ℝ) (b : ι → ℝ) : Matrix Unit (Unit ⊕ ι) ℝ :=
  (1 / omega) • Matrix.fromCols (Matrix.of fun _ _ ↦ omega - a) (Matrix.of fun _ j ↦ b j)

/-- Downward-record generator `G = [[-a, b], [t, T]]` in `(5.15)` (`eq:G_ubv`). -/
@[expose]
def uvGenerator {ι : Type*} [Fintype ι] (a : ℝ) (b : ι → ℝ) (T : Matrix ι ι ℝ) :
    Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ -a) (Matrix.of fun _ j ↦ b j)
    (Matrix.of fun i _ ↦ (-(T *ᵥ (1 : ι → ℝ))) i) T

/-- Termination normalization `IsTerminatingTwoSpaceRAP` holds for the unbounded-variation RAP
embedding `(5.8)`–`(5.9)` whenever `0 ≤ η`, `0 ≤ q`, `0 < λ + q`, and `α ⬝ᵥ 1 = 1`
(unconditionally in `ω` and `T`, since `uvCMinus ω T *ᵥ 1 + uvDMinusPlus ω *ᵥ 1 = 0`). -/
theorem isTerminatingTwoSpaceRAP_uv {ι : Type*} [Fintype ι]
    {eta lam q : ℝ} (heta : 0 ≤ eta) (hq : 0 ≤ q) (hlq : 0 < lam + q)
    {α : ι → ℝ} (hα : α ⬝ᵥ (1 : ι → ℝ) = 1) (omega : ℝ) (T : Matrix ι ι ℝ) :
    IsTerminatingTwoSpaceRAP (uvCPlus eta) (uvCMinus omega T)
      (uvDPlusMinus eta lam q α) (uvDMinusPlus omega) := by
  refine ⟨fun _ ↦ ?_, fun p ↦ ?_⟩
  · have hαsum : ∑ j : ι, α j = 1 := by simpa [dotProduct] using hα
    have hsum : (uvCPlus eta *ᵥ (1 : Unit → ℝ) +
        uvDPlusMinus eta lam q α *ᵥ (1 : Unit ⊕ ι → ℝ)) () = -(eta * (q / (lam + q))) := by
      simp only [Pi.add_apply, uvCPlus, uvDPlusMinus, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        Matrix.one_apply, ↓reduceIte, Pi.one_apply, mul_one, Fintype.univ_punit,
        Finset.sum_singleton, smul_eq_mul, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.zero_apply, zero_add, Matrix.of_apply,
        ← Finset.mul_sum, hαsum]
      field_simp [hlq.ne']; ring
    rw [hsum, Pi.zero_apply]; exact neg_nonpos.mpr (mul_nonneg heta (div_nonneg hq hlq.le))
  · rcases p with u | i <;>
      simp [Pi.add_apply, uvCMinus, uvDMinusPlus, Matrix.mulVec, dotProduct]

/-- Identification `downwardRecordGenerator (uvCMinus ω T) (uvDMinusPlus ω) (uvPsiFromAB ω a b) =
uvGenerator a b T` (`eq:G_ubv`) for `ω ≠ 0`. -/
theorem uvDownwardRecordGenerator_eq {ι : Type*} [Fintype ι]
    {omega : ℝ} (hω : omega ≠ 0) (a : ℝ) (b : ι → ℝ) (T : Matrix ι ι ℝ) :
    downwardRecordGenerator (uvCMinus omega T) (uvDMinusPlus omega) (uvPsiFromAB omega a b) =
      uvGenerator a b T := by
  rw [downwardRecordGenerator, uvCMinus, uvDMinusPlus, uvPsiFromAB, Matrix.mul_smul,
    Matrix.fromRows_mul_fromCols, Matrix.fromBlocks_smul, Matrix.fromBlocks_add]
  congr 1
  · ext _ _; simp [Matrix.mul_apply, hω]; ring
  · ext _ j; simp [Matrix.mul_apply, hω]
  all_goals ext _ _; simp

/-- Recursive pair sequence `(a_n, b_n)` in `(2.17)`–`(2.18)` (`eq:b_recursion`–`eq:a_recursion`)
starting from `a_0 = ω_{λ+q}`, `b_0 = 0`. -/
@[expose]
noncomputable def uvABIter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (sigma d lam q : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) : ℕ → ℝ × (ι → ℝ)
  | 0 => (whOmega sigma d lam q, 0)
  | n + 1 =>
    let ab := uvABIter sigma d lam q α T n
    let ω := whOmega sigma d lam q
    let η := whEta sigma d lam q
    let bNext := ((2 * lam / sigma ^ 2) • α + (ω - ab.1) • ab.2) ᵥ*
      (η • (1 : Matrix ι ι ℝ) - T)⁻¹
    let aNext := ω - (sigma ^ 2 / (2 * Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)))) *
      ((ω - ab.1) ^ 2 + bNext ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))))
    (aNext, bNext)

private theorem isUnit_unitMatrix {x : ℝ} (hx : x ≠ 0) :
    IsUnit (Matrix.of fun (_ _ : Unit) ↦ x) :=
  ⟨⟨Matrix.of fun _ _ ↦ x, Matrix.of fun _ _ ↦ x⁻¹,
    by ext _ _; simp [Matrix.mul_apply, hx], by ext _ _; simp [Matrix.mul_apply, hx]⟩, rfl⟩

private theorem unitMatrix_inv {x : ℝ} (hx : x ≠ 0) :
    (Matrix.of fun (_ _ : Unit) ↦ x)⁻¹ = Matrix.of fun _ _ ↦ x⁻¹ :=
  Matrix.inv_eq_right_inv (by ext _ _; simp [Matrix.mul_apply, hx])

private theorem uv_etaSubCMinus_blk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (omega eta : ℝ) (T : Matrix ι ι ℝ) :
    eta • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - uvCMinus omega T =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ eta + omega) 0
        (Matrix.of fun i _ ↦ -(-(T *ᵥ (1 : ι → ℝ))) i)
        (eta • (1 : Matrix ι ι ℝ) - T) := by
  ext p q; rcases p with u | i <;> rcases q with v | j <;>
    simp [uvCMinus, Matrix.one_apply, sub_eq_add_neg]

private theorem uv_etaSubCMinus_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {omega eta : ℝ} (hωη : eta + omega ≠ 0) {T : Matrix ι ι ℝ}
    (hT : IsUnit (eta • (1 : Matrix ι ι ℝ) - T)) :
    (eta • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - uvCMinus omega T)⁻¹ =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (eta + omega)⁻¹) 0
        ((eta + omega)⁻¹ • Matrix.of fun i _ ↦
          ((eta • (1 : Matrix ι ι ℝ) - T)⁻¹ *ᵥ (-(T *ᵥ (1 : ι → ℝ)))) i)
        (eta • (1 : Matrix ι ι ℝ) - T)⁻¹ := by
  rw [uv_etaSubCMinus_blk, Matrix.inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _
    ⟨fun _ ↦ hT, fun _ ↦ isUnit_unitMatrix hωη⟩, unitMatrix_inv hωη]
  congr 1; ext i _; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Equivalence between `IsRiccatiSolution` for the unbounded-variation RAP embedding
`(5.8)`–`(5.9)` at `Ψ = (1 / ω) ((ω - a), b)` and Ivanovs's coupled system `(2.15)`–`(2.16)`
(`eq:ivanovs_scalar` and `eq:ivanovs_vector`). -/
theorem isRiccatiSolution_uv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sigma d lam q : ℝ} (hσ : sigma ≠ 0) (hlq : 0 < lam + q)
    (α : ι → ℝ) (T : Matrix ι ι ℝ) (a : ℝ) (b : ι → ℝ) :
    IsRiccatiSolution (uvCPlus (whEta sigma d lam q)) (uvCMinus (whOmega sigma d lam q) T)
        (uvDPlusMinus (whEta sigma d lam q) lam q α) (uvDMinusPlus (whOmega sigma d lam q))
        (uvPsiFromAB (whOmega sigma d lam q) a b) ↔
      sigma ^ 2 * a ^ 2 - 2 * d * a - 2 * (lam + q) +
          sigma ^ 2 * (b ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ)))) = 0 ∧
        sigma ^ 2 • (b ᵥ* ((a - 2 * d / sigma ^ 2) • (1 : Matrix ι ι ℝ) - T)) = (2 * lam) • α := by
  set ω := whOmega sigma d lam q
  set η := whEta sigma d lam q
  obtain ⟨hωpos, _⟩ := whOmega_pos_and_whEta_pos hσ hlq
  have hω : ω ≠ 0 := hωpos.ne'
  have hden : ω * sigma ^ 2 ≠ 0 := mul_ne_zero hω (pow_ne_zero 2 hσ)
  have hsub : ω - η = 2 * d / sigma ^ 2 := whOmega_sub_whEta hσ d lam q
  have hmul : ω * η = 2 * (lam + q) / sigma ^ 2 := whOmega_mul_whEta hσ hlq.le
  have hmul' : ω * η * sigma ^ 2 = 2 * (lam + q) := by field_simp [hσ] at hmul; linarith
  have hsub' : (ω - η) * sigma ^ 2 = 2 * d := by field_simp [hσ] at hsub; linarith
  rw [isRiccatiSolution_iff, ← sub_eq_zero]
  set M : Matrix Unit (Unit ⊕ ι) ℝ :=
    (uvCPlus η * uvPsiFromAB ω a b + uvPsiFromAB ω a b * uvCMinus ω T) -
      (-uvDPlusMinus η lam q α - uvPsiFromAB ω a b * uvDMinusPlus ω * uvPsiFromAB ω a b)
  have hdiff_inl : M () (Sum.inl ()) =
      (1 / (ω * sigma ^ 2)) * (sigma ^ 2 * a ^ 2 - 2 * d * a - 2 * (lam + q) +
        sigma ^ 2 * (b ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))))) := by
    simp only [M, uvCPlus, uvCMinus, uvDPlusMinus, uvDMinusPlus, uvPsiFromAB, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.fromCols_apply_inl, Matrix.zero_apply, Matrix.mul_apply, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, smul_eq_mul, dotProduct, Finset.mul_sum,
      mul_zero, Finset.sum_const_zero]
    field_simp [hω, hσ]
    have hsum : (∑ x : ι, sigma ^ 2 * b x * (-(T *ᵥ (1 : ι → ℝ))) x) =
        sigma ^ 2 * ∑ x : ι, b x * (-(T *ᵥ (1 : ι → ℝ))) x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsum]
    linear_combination -ω * hmul' - a * ω * hsub'
  have hdiff_inr : ∀ j : ι, M () (Sum.inr j) =
      (1 / (ω * sigma ^ 2)) * ((2 * lam) • α j -
        sigma ^ 2 * (b ᵥ* ((a - 2 * d / sigma ^ 2) • (1 : Matrix ι ι ℝ) - T)) j) := by
    intro j
    rw [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one]
    simp only [M, uvCPlus, uvCMinus, uvDPlusMinus, uvDMinusPlus, uvPsiFromAB, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,
      Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.fromCols_apply_inr, Matrix.zero_apply, Matrix.mul_apply, Fintype.univ_punit,
      Finset.sum_singleton, Matrix.of_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
      Pi.sub_apply, Pi.smul_apply, mul_zero, Finset.sum_const_zero]
    field_simp [hω, hlq.ne', hσ]
    linear_combination ω * lam * α j * hmul' + ω * b j * (lam + q) * hsub'
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := congr_fun (congr_fun h ()) (Sum.inl ())
      rw [Matrix.zero_apply, hdiff_inl, mul_eq_zero, one_div, inv_eq_zero] at h0
      exact h0.resolve_left hden
    · ext j
      have hj := congr_fun (congr_fun h ()) (Sum.inr j)
      rw [Matrix.zero_apply, hdiff_inr, mul_eq_zero, one_div, inv_eq_zero] at hj
      exact (sub_eq_zero.mp (hj.resolve_left hden)).symm
  · rintro ⟨hsc, hvec⟩
    ext _ p
    cases p with
    | inl u => rw [Matrix.zero_apply, hdiff_inl, hsc, mul_zero]
    | inr j =>
      have hj : sigma ^ 2 * (b ᵥ* ((a - 2 * d / sigma ^ 2) • (1 : Matrix ι ι ℝ) - T)) j =
          (2 * lam) • α j := congr_fun hvec j
      rw [Matrix.zero_apply, hdiff_inr, hj, sub_self, mul_zero]

/-- Equivalence between the Sylvester sequence `eq:psi_sylvester` for `(5.8)`–`(5.9)` and the
recursive pair sequence `(a_n, b_n)` of `(2.17)`–`(2.18)` (`eq:b_recursion`–`eq:a_recursion`). -/
theorem isSylvesterSeq_uv_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {sigma d lam q : ℝ} (hσ : sigma ≠ 0) (hlq : 0 < lam + q)
    {T : Matrix ι ι ℝ} (hT : IsUnit (whEta sigma d lam q • (1 : Matrix ι ι ℝ) - T))
    (α : ι → ℝ) (Ψseq : ℕ → Matrix Unit (Unit ⊕ ι) ℝ) :
    IsSylvesterSeq (uvCPlus (whEta sigma d lam q)) (uvCMinus (whOmega sigma d lam q) T)
        (uvDPlusMinus (whEta sigma d lam q) lam q α) (uvDMinusPlus (whOmega sigma d lam q))
        Ψseq ↔
      ∀ n : ℕ, Ψseq n = uvPsiFromAB (whOmega sigma d lam q)
        (uvABIter sigma d lam q α T n).1 (uvABIter sigma d lam q α T n).2 := by
  set ω := whOmega sigma d lam q
  set η := whEta sigma d lam q
  obtain ⟨hωpos, hηpos⟩ := whOmega_pos_and_whEta_pos hσ hlq
  have hω : ω ≠ 0 := hωpos.ne'
  have hωη : η + ω ≠ 0 := (add_pos hηpos hωpos).ne'
  have hadd : ω + η = 2 * Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) / sigma ^ 2 :=
    whOmega_add_whEta hσ d lam q
  have hmul : ω * η = 2 * (lam + q) / sigma ^ 2 := whOmega_mul_whEta hσ hlq.le
  have hsqrt_pos : 0 < Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)) :=
    Real.sqrt_pos.mpr (by positivity)
  have hU : IsUnit (η • (1 : Matrix (Unit ⊕ ι) (Unit ⊕ ι) ℝ) - uvCMinus ω T) := by
    rw [uv_etaSubCMinus_blk, Matrix.isUnit_fromBlocks_zero₁₂]
    exact ⟨isUnit_unitMatrix hωη, hT⟩
  have hηlam : η * (lam / (lam + q)) = 2 * lam / (sigma ^ 2 * ω) := by
    have hmul' : ω * η * sigma ^ 2 = 2 * (lam + q) := by field_simp [hσ] at hmul; linarith
    field_simp [hω, hlq.ne', hσ]; linear_combination lam * hmul'
  have hinv_coeff :
      (η + ω)⁻¹ = sigma ^ 2 / (2 * Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q))) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [add_comm η ω, hadd]; field_simp [hσ, hsqrt_pos.ne']
  set bStep : ℝ → (ι → ℝ) → ι → ℝ := fun a b ↦
    ((2 * lam / sigma ^ 2) • α + (ω - a) • b) ᵥ* (η • (1 : Matrix ι ι ℝ) - T)⁻¹
  set aStep : ℝ → (ι → ℝ) → ℝ := fun a b ↦
    ω - (sigma ^ 2 / (2 * Real.sqrt (d ^ 2 + 2 * sigma ^ 2 * (lam + q)))) *
      ((ω - a) ^ 2 + bStep a b ⬝ᵥ (-(T *ᵥ (1 : ι → ℝ))))
  have hstep_eq : ∀ (a : ℝ) (b : ι → ℝ),
      unitSylvesterStep η (uvCMinus ω T) (uvDPlusMinus η lam q α) (uvDMinusPlus ω)
        (uvPsiFromAB ω a b) = uvPsiFromAB ω (aStep a b) (bStep a b) := by
    intro a b
    rw [unitSylvesterStep, uv_etaSubCMinus_inv hωη hT, uvPsiFromAB, uvDPlusMinus, uvDMinusPlus]
    have hlhs_cols :
        Matrix.fromCols (0 : Matrix Unit Unit ℝ)
            (Matrix.of fun (_ : Unit) j ↦ η * (lam / (lam + q)) * α j) +
          ((1 / ω) • Matrix.fromCols (Matrix.of fun (_ _ : Unit) ↦ ω - a)
            (Matrix.of fun (_ : Unit) j ↦ b j)) *
            Matrix.fromRows (Matrix.of fun (_ _ : Unit) ↦ ω) (0 : Matrix ι Unit ℝ) *
            ((1 / ω) • Matrix.fromCols (Matrix.of fun (_ _ : Unit) ↦ ω - a)
              (Matrix.of fun (_ : Unit) j ↦ b j)) =
        Matrix.fromCols
          (Matrix.of fun (_ _ : Unit) ↦ (1 / ω) ^ 2 * ((ω - a) * ω) * (ω - a))
          (Matrix.of fun (_ : Unit) j ↦ η * (lam / (lam + q)) * α j +
            (1 / ω) ^ 2 * ((ω - a) * ω) * b j) := by
      rw [Matrix.smul_mul, Matrix.fromCols_mul_fromRows, Matrix.mul_smul, Matrix.smul_mul]
      ext _ p; rcases p with u | j <;> simp [sq, mul_assoc, Matrix.mul_apply]
    rw [hlhs_cols, Matrix.fromCols_mul_fromBlocks]
    ext _ p; cases p with
    | inl u =>
      simp only [uvPsiFromAB, aStep, bStep, Matrix.smul_apply, Matrix.fromCols_apply_inl,
        Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, Fintype.univ_punit,
        Finset.sum_singleton, Matrix.of_apply, smul_eq_mul, Matrix.vecMul, dotProduct,
        Pi.smul_apply, Pi.add_apply]
      have hpull : ∀ f : ι → ℝ,
          ∑ i : ι, f i * ((η + ω)⁻¹ *
            ∑ j : ι, (η • (1 : Matrix ι ι ℝ) - T)⁻¹ i j * (-(T *ᵥ (1 : ι → ℝ))) j) =
          (η + ω)⁻¹ * ∑ i : ι, f i *
            ∑ j : ι, (η • (1 : Matrix ι ι ℝ) - T)⁻¹ i j * (-(T *ᵥ (1 : ι → ℝ))) j :=
        fun f ↦ by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      have hvec_eq : ∑ i : ι, (η * (lam / (lam + q)) * α i +
            (1 / ω) ^ 2 * ((ω - a) * ω) * b i) *
            ∑ j : ι, (η • (1 : Matrix ι ι ℝ) - T)⁻¹ i j * (-(T *ᵥ (1 : ι → ℝ))) j =
          (1 / ω) * ∑ j : ι, (∑ i : ι, (2 * lam / sigma ^ 2 * α i + (ω - a) * b i) *
            (η • (1 : Matrix ι ι ℝ) - T)⁻¹ i j) * (-(T *ᵥ (1 : ι → ℝ))) j := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hηlam]; field_simp [hω, hσ]
      rw [hpull, hvec_eq, hinv_coeff]; field_simp [hω, hσ, hsqrt_pos.ne']; ring
    | inr j =>
      simp only [uvPsiFromAB, bStep, Matrix.smul_apply, Matrix.fromCols_apply_inr,
        Matrix.mul_zero, zero_add, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul,
        Matrix.vecMul, dotProduct, Pi.smul_apply, Pi.add_apply]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hηlam]; field_simp [hω, hσ]
  have hzero : (0 : Matrix Unit (Unit ⊕ ι) ℝ) =
      uvPsiFromAB ω (uvABIter sigma d lam q α T 0).1 (uvABIter sigma d lam q α T 0).2 := by
    ext _ p; rcases p with u | j <;> simp [uvABIter, uvPsiFromAB, ω]
  rw [uvCPlus, isSylvesterSeq_unit_iff hU]
  constructor
  · rintro rfl n; induction n with
    | zero => exact hzero
    | succ n ih => dsimp only [unitSylvesterIter, uvABIter]; rw [ih, hstep_eq]
  · intro h; funext n; induction n with
    | zero => rw [h 0]; exact hzero.symm
    | succ n ih =>
      rw [h (n + 1)]; dsimp only [unitSylvesterIter, uvABIter]; rw [← ih, h n, hstep_eq]

end UnboundedVariationRAP

end Papers.arxiv_2604_08889
