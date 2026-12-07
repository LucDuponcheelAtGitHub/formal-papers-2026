module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Wiratama, Kenneth Duru, Yunho Kim, "A
   space-time dual-pairing summation-by-parts framework for forward and adjoint wave equations",
   arXiv:2603.17014, https://arxiv.org/abs/2603.17014. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17014.SemiDiscrete
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fully Discrete DP-SBP Forward Wave Approximation and Energy Stability

Formalization of Section 3.2.1 (time upwind assumption `(B.1)`, Eq. (38); fully discrete space-time
formulation and SAT, Eqs. (39)–(41); auxiliary first-order velocity system, Eqs. (42)–(43);
discrete energy Eq. (44), stability Lemma 2 (Eq. (45)), Theorems 9 and 10 (Eqs. (47)–(48)); and
penalized time derivative formulation, Eqs. (49)–(50)) of Wiratama–Duru–Kim, *A space-time
dual-pairing summation-by-parts framework for forward and adjoint wave equations*
(`arXiv:2603.17014v2`), proved under standard Lean axioms.

## Main declarations

- Space-time grid vectors & Kronecker inner products: `timeSlice`, `spaceTimeWeights`,
  `genWeightedInner_spaceTimeWeights_eq_sum_timeSlice`, `timeSlice_kronecker_mulVec`,
  `quadForm_kronecker_nonneg_of_diag_inner`.
- Assumption `(B.1)` (`template.tex`, Eq. (38)): `timeSOp`, `IsTimeUpwindOperator`,
  `isTimeUpwindOperator_left_of_isDPSBP`, `isTimeUpwindOperator_avg_of_isDPSBP`.
- Fully discrete forward & auxiliary formulations (Eqs. (39)–(43)): `padInit`, `fullyDiscreteSAT`,
  `IsFullyDiscreteForwardSol`, `auxVelocity`, `IsFullyDiscreteAuxSol`,
  `fullyDiscreteForward_iff_aux`.
- Energy estimates (Eqs. (44)–(48)): `fullyDiscreteEnergy`, `fullyDiscreteBT`,
  `fullyDiscreteBT_nonneg`, `fullyDiscrete_energy_identity`, `fullyDiscrete_energy_lemma`
  (Lemma 2), `fullyDiscrete_energy_conservation_bound` (Theorem 9),
  `fullyDiscrete_energy_damped_bound` (Theorem 10).
- Penalized time operators (Eqs. (49)–(50)) & witness: `penalizedTimeOp`,
  `fullyDiscreteTildeSAT`, `IsFullyDiscretePenalizedSol`, `fullyDiscreteForward_iff_penalized`,
  `fullyDiscreteForward_trapezoidal_witness`.
-/

public section

namespace Papers.arxiv_2603_17014

open NumericalAnalysis.SummationByParts
open scoped Matrix Kronecker

/-! ### Section 1: Space-Time Grid Vectors and Kronecker Inner Products -/

section SpaceTimeKronecker

/-- Extract the spatial vector $\mathbf{U}_k \in \mathbb{R}^N$ at time level $k \in \mathrm{Fin}\,M$
from a space-time vector $\mathbf{U} \in \mathbb{R}^{MN}$. -/
@[expose, nolint defsWithUnderscore]
def timeSlice {M N : ℕ} (U : Fin M × Fin N → ℝ) (k : Fin M) : Fin N → ℝ := fun i ↦ U (k, i)
theorem timeSlice_def {M N : ℕ} (U : Fin M × Fin N → ℝ) (k : Fin M) :
    timeSlice U k = fun i ↦ U (k, i) := rfl
@[simp, grind =] theorem timeSlice_apply {M N : ℕ} (U : Fin M × Fin N → ℝ) (k : Fin M)
    (i : Fin N) : timeSlice U k i = U (k, i) := rfl
@[simp, grind =] theorem timeSlice_zero {M N : ℕ} (k : Fin M) :
    timeSlice (0 : Fin M × Fin N → ℝ) k = 0 := rfl
@[simp, grind =] theorem timeSlice_add {M N : ℕ} (U V : Fin M × Fin N → ℝ) (k : Fin M) :
    timeSlice (U + V) k = timeSlice U k + timeSlice V k := rfl
@[simp, grind =] theorem timeSlice_sub {M N : ℕ} (U V : Fin M × Fin N → ℝ) (k : Fin M) :
    timeSlice (U - V) k = timeSlice U k - timeSlice V k := rfl
@[simp, grind =] theorem timeSlice_smul {M N : ℕ} (a : ℝ) (U : Fin M × Fin N → ℝ) (k : Fin M) :
    timeSlice (a • U) k = a • timeSlice U k := rfl

/-- Space-time quadrature weights $(h_k \Delta t) w_i$ corresponding to $H_t \otimes H_x$ with
$H_t = \mathrm{diag}(h_1 \Delta t, \dots, h_M \Delta t)$. -/
@[expose, nolint defsWithUnderscore]
def spaceTimeWeights {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ) (wx : Fin N → ℝ) : Fin M × Fin N → ℝ :=
  fun ki ↦ (h ki.1 * Δt) * wx ki.2
theorem spaceTimeWeights_def {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ) (wx : Fin N → ℝ) :
    spaceTimeWeights h Δt wx = fun ki ↦ (h ki.1 * Δt) * wx ki.2 := rfl
@[simp, grind =] theorem spaceTimeWeights_apply {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ)
    (wx : Fin N → ℝ) (ki : Fin M × Fin N) :
    spaceTimeWeights h Δt wx ki = (h ki.1 * Δt) * wx ki.2 := rfl

/-- Decomposition of the space-time weighted inner product with weights `spaceTimeWeights h Δt wx`
into a time-weighted sum of spatial weighted inner products. -/
theorem genWeightedInner_spaceTimeWeights_eq_sum_timeSlice {M N : ℕ} (h : Fin M → ℝ) (Δt : ℝ)
    (wx : Fin N → ℝ) (U V : Fin M × Fin N → ℝ) :
    genWeightedInner (spaceTimeWeights h Δt wx) U V =
      ∑ k : Fin M, (h k * Δt) * weightedInner wx (timeSlice U k) (timeSlice V k) := by
  rw [genWeightedInner_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [weightedInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [spaceTimeWeights_apply, timeSlice_apply]; ring

theorem kronecker_neg_left {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : ((-A) ⊗ₖ B) = -(A ⊗ₖ B) := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp

theorem kronecker_neg_right {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : (A ⊗ₖ (-B)) = -(A ⊗ₖ B) := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp

theorem kronecker_sub_left {M N : ℕ} (A₁ A₂ : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) : ((A₁ - A₂) ⊗ₖ B) = (A₁ ⊗ₖ B) - (A₂ ⊗ₖ B) := by
  ext ⟨k, i⟩ ⟨l, j⟩; simp [sub_mul]

theorem timeSlice_kronecker_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (U : Fin M × Fin N → ℝ) (k : Fin M) :
    timeSlice ((A ⊗ₖ B) *ᵥ U) k = ∑ l : Fin M, A k l • (B *ᵥ timeSlice U l) := by
  ext i; simp only [timeSlice_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

theorem dotProduct_kronecker_mulVec {M N : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (B : Matrix (Fin N) (Fin N) ℝ) (U V : Fin M × Fin N → ℝ) :
    U ⬝ᵥ ((A ⊗ₖ B) *ᵥ V) =
      ∑ k : Fin M, ∑ l : Fin M, A k l * (timeSlice U k ⬝ᵥ (B *ᵥ timeSlice V l)) := by
  simp only [dotProduct, Fintype.sum_prod_type, Matrix.mulVec, Matrix.kronecker_apply,
    Finset.mul_sum, timeSlice_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of $\mathbf{U}^\top (S_t \otimes B^\top H_x B) \mathbf{U}$ when $S_t$ is
positive semidefinite and $w_x \ge 0$. -/
theorem quadForm_kronecker_nonneg_of_diag_inner {M N : ℕ} {St : Matrix (Fin M) (Fin M) ℝ}
    (hSt : ∀ f : Fin M → ℝ, 0 ≤ f ⬝ᵥ (St *ᵥ f)) {wx : Fin N → ℝ} (hwx : ∀ i, 0 ≤ wx i)
    (B : Matrix (Fin N) (Fin N) ℝ) (U : Fin M × Fin N → ℝ) :
    0 ≤ U ⬝ᵥ ((St ⊗ₖ (Bᵀ * Matrix.diagonal wx * B)) *ᵥ U) := by
  rw [dotProduct_kronecker_mulVec]
  have hinner : ∀ k l : Fin M,
      timeSlice U k ⬝ᵥ ((Bᵀ * Matrix.diagonal wx * B) *ᵥ timeSlice U l) =
        weightedInner wx (B *ᵥ timeSlice U k) (B *ᵥ timeSlice U l) := fun k l ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, weightedInner_eq_dotProduct]
  simp_rw [hinner, weightedInner_def, Finset.mul_sum]
  have hreord : ∑ k : Fin M, ∑ l : Fin M, ∑ i : Fin N,
        St k l * (wx i * ((B *ᵥ timeSlice U k) i * (B *ᵥ timeSlice U l) i)) =
      ∑ i : Fin N, ∑ k : Fin M, ∑ l : Fin M,
        St k l * (wx i * ((B *ᵥ timeSlice U k) i * (B *ᵥ timeSlice U l) i)) := by
    calc ∑ k : Fin M, ∑ l : Fin M, ∑ i : Fin N,
          St k l * (wx i * ((B *ᵥ timeSlice U k) i * (B *ᵥ timeSlice U l) i))
        = ∑ k : Fin M, ∑ i : Fin N, ∑ l : Fin M,
          St k l * (wx i * ((B *ᵥ timeSlice U k) i * (B *ᵥ timeSlice U l) i)) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ k : Fin M, ∑ l : Fin M,
          St k l * (wx i * ((B *ᵥ timeSlice U k) i * (B *ᵥ timeSlice U l) i)) := Finset.sum_comm
  rw [hreord]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  let φ : Fin M → ℝ := fun k ↦ (B *ᵥ timeSlice U k) i
  have hterm : ∑ k : Fin M, ∑ l : Fin M, St k l * (wx i * (φ k * φ l)) =
      wx i * (φ ⬝ᵥ (St *ᵥ φ)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_; ring
  rw [hterm]; exact mul_nonneg (hwx i) (hSt φ)

end SpaceTimeKronecker

/-! ### Section 2: Time Upwind Assumption `(B.1)` (`template.tex`, Eq. (38)) -/

section TimeUpwind

/-- Symmetric part $S_t^{(j)} = Q_t^{(j)} + (Q_t^{(j)})^\top$ of the shifted stiffness matrix
$Q_t^{(j)} = H_t D_t^{(j)} - \frac{1}{2}(e_M e_M^\top - e_1 e_1^\top)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def timeSOp {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  shiftedStiffness ht Dt + (shiftedStiffness ht Dt)ᵀ
theorem timeSOp_def {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) :
    timeSOp ht Dt = shiftedStiffness ht Dt + (shiftedStiffness ht Dt)ᵀ := rfl

/-- Time upwind positivity condition $\mathbf{f}^\top S_t^{(j)} \mathbf{f} \ge 0$ for all
$\mathbf{f} \in \mathbb{R}^M$. -/
@[expose, nolint defsWithUnderscore]
def IsTimeUpwindOperator {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) : Prop :=
  ∀ f : Fin M → ℝ, 0 ≤ f ⬝ᵥ (timeSOp ht Dt *ᵥ f)
theorem isTimeUpwindOperator_def {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) :
    IsTimeUpwindOperator ht Dt = (∀ f : Fin M → ℝ, 0 ≤ f ⬝ᵥ (timeSOp ht Dt *ᵥ f)) := rfl

/-- A left-biased DP-SBP operator $D_t^-$ satisfies the time upwind condition with
$S_t^{(-)} = H_t(D_t^- - D_t^+)$. -/
theorem isTimeUpwindOperator_left_of_isDPSBP {M : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {t ht : Fin M → ℝ} {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ}
    (h : IsDPSBPOperator F t ht Dpt Dmt) :
    IsTimeUpwindOperator ht Dmt := by
  have hS : timeSOp ht Dmt = Matrix.diagonal ht * (Dmt - Dpt) := by
    rw [timeSOp_def, shiftedStiffness_def, Matrix.transpose_sub, Matrix.transpose_smul,
      sbpBoundaryOp_transpose M]
    have h1 := h.sbp_eq
    simp_rw [stiffnessMatrix_def] at h1 ⊢
    rw [Matrix.mul_sub]
    ext i j
    have e1 := congrFun (congrFun h1 i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at e1 ⊢
    linarith
  intro f; rw [hS, ← Matrix.mulVec_mulVec, ← weightedInner_eq_dotProduct, ← neg_nonpos,
    ← weightedInner_neg_right, ← Matrix.neg_mulVec, neg_sub]
  exact h.dissipative f

/-- The averaged centered SBP operator $D_t = \frac{1}{2}(D_t^+ + D_t^-)$ satisfies
$S_t^{(0)} = 0$ and hence the time upwind condition with equality. -/
theorem isTimeUpwindOperator_avg_of_isDPSBP {M : ℕ} {F : Submodule ℝ (ℝ → ℝ)}
    {t ht : Fin M → ℝ} {Dpt Dmt : Matrix (Fin M) (Fin M) ℝ}
    (h : IsDPSBPOperator F t ht Dpt Dmt) :
    timeSOp ht (dpAverage Dpt Dmt) = 0 ∧ IsTimeUpwindOperator ht (dpAverage Dpt Dmt) := by
  have hS0 : timeSOp ht (dpAverage Dpt Dmt) = 0 := by
    rw [timeSOp_def, shiftedStiffness_def, stiffnessMatrix_def, dpAverage_def,
      Matrix.transpose_sub, Matrix.transpose_smul, sbpBoundaryOp_transpose M,
      Matrix.mul_smul, Matrix.mul_add, Matrix.transpose_smul, Matrix.transpose_add]
    have h1 := h.sbp_eq
    have h2 := h.sbp_eq_symm
    rw [stiffnessMatrix_def, stiffnessMatrix_def] at h1 h2
    ext i j
    have e1 := congrFun (congrFun h1 i) j
    have e2 := congrFun (congrFun h2 i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul] at e1 e2 ⊢
    linarith
  exact ⟨hS0, fun f ↦ by rw [hS0]; simp⟩

end TimeUpwind

/-! ### Section 3: Fully Discrete Forward and Auxiliary Systems (Eqs. (39)–(43)) -/

section FullyDiscreteFormulation

/-- Pad a spatial initial vector $\mathbf{f} \in \mathbb{R}^N$ to
$(e_1 \otimes I_x)\mathbf{f} \in \mathbb{R}^{MN}$. -/
@[expose, nolint defsWithUnderscore]
def padInit {M N : ℕ} (f : Fin N → ℝ) : Fin M × Fin N → ℝ := fun ki ↦ stdBasisFirst M ki.1 * f ki.2
theorem padInit_def {M N : ℕ} (f : Fin N → ℝ) :
    padInit f = fun ki ↦ stdBasisFirst M ki.1 * f ki.2 := rfl
@[simp, grind =] theorem padInit_apply {M N : ℕ} (f : Fin N → ℝ) (ki : Fin M × Fin N) :
    padInit f ki = stdBasisFirst M ki.1 * f ki.2 := rfl
@[simp, grind =] theorem padInit_zero {M N : ℕ} :
    padInit (0 : Fin N → ℝ) = (0 : Fin M × Fin N → ℝ) := by
  ext ki; simp

theorem timeSlice_padInit {M N : ℕ} (f : Fin N → ℝ) (k : Fin M) :
    timeSlice (padInit f) k = stdBasisFirst M k • f := by
  ext i; simp [timeSlice_apply, padInit_apply]

theorem projFirst_kron_one_mulVec {M N : ℕ} (hM : 0 < M) (U : Fin M × Fin N → ℝ) :
    ((projFirst M ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) = padInit (timeSlice U ⟨0, hM⟩) := by
  ext ⟨k, i⟩
  have h1 := congrFun (timeSlice_kronecker_mulVec (projFirst M)
    (1 : Matrix (Fin N) (Fin N) ℝ) U k) i
  simp only [timeSlice_apply, projFirst_apply, Matrix.one_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, padInit_apply, stdBasisFirst_apply] at h1 ⊢
  rw [h1, Finset.sum_eq_single ⟨0, hM⟩ (fun l _ hl ↦ by
      simp [show l.1 ≠ 0 from fun h ↦ hl (Fin.ext h)])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp

/-- Simultaneous approximation term $\mathrm{SAT}$ imposing initial conditions weakly in time,
parameterized by the temporal diagonal norm entries `ht`
(where $H_t = \mathrm{diag}(h_1 \Delta t, \dots, h_M \Delta t)$). -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteSAT {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR μ1 μ2 μ3 μ4 : ℝ)
    (f g : Fin N → ℝ) (U : Fin M × Fin N → ℝ) : Fin M × Fin N → ℝ :=
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  let HinvE1 := diagInv ht * projFirst M
  μ1 • ((HinvE1 ⊗ₖ σB) *ᵥ (U - padInit f)) +
  μ2 • (((Dti * HinvE1) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (U - padInit f)) +
  μ3 • ((HinvE1 ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
    (((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) - padInit g)) +
  μ4 • (((HinvE1 * HinvE1) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (U - padInit f))

theorem fullyDiscreteSAT_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR μ1 μ2 μ3 μ4 : ℝ)
    (f g : Fin N → ℝ) (U : Fin M × Fin N → ℝ) :
    fullyDiscreteSAT ht wx c σ Dti Dtj αL βL αR βR μ1 μ2 μ3 μ4 f g U =
      μ1 • (((diagInv ht * projFirst M) ⊗ₖ
        (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ (U - padInit f)) +
      μ2 • (((Dti * (diagInv ht * projFirst M)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        (U - padInit f)) +
      μ3 • (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        (((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) - padInit g)) +
      μ4 • ((((diagInv ht * projFirst M) * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (U - padInit f)) := rfl

/-- Fully discrete space-time DP-SBP forward wave system. -/
@[expose, nolint defsWithUnderscore]
def IsFullyDiscreteForwardSol {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR μ1 μ2 μ3 μ4 : ℝ) (f g : Fin N → ℝ)
    (Sbar U : Fin M × Fin N → ℝ) : Prop :=
  (((Dti * Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) +
  ((Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U) -
  (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) =
    fullyDiscreteSAT ht wx c σ Dti Dtj αL βL αR βR μ1 μ2 μ3 μ4 f g U + Sbar

theorem isFullyDiscreteForwardSol_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR μ1 μ2 μ3 μ4 : ℝ) (f g : Fin N → ℝ)
    (Sbar U : Fin M × Fin N → ℝ) :
    IsFullyDiscreteForwardSol ht wx c σ Dti Dtj Dmx αL βL αR βR μ1 μ2 μ3 μ4 f g Sbar U =
      ((((Dti * Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) +
      ((Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U) -
      (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) =
        fullyDiscreteSAT ht wx c σ Dti Dtj αL βL αR βR μ1 μ2 μ3 μ4 f g U + Sbar) := rfl

/-- Auxiliary velocity field $\mathbf{V} = (D_t^{(j)} \otimes I_x)\mathbf{U} -
\mu_1 (H_t^{-1} e_1 e_1^\top \otimes I_x)(\mathbf{U} - \mathbf{F})$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def auxVelocity {M N : ℕ} (ht : Fin M → ℝ) (Dtj : Matrix (Fin M) (Fin M) ℝ)
    (μ1 : ℝ) (f : Fin N → ℝ) (U : Fin M × Fin N → ℝ) : Fin M × Fin N → ℝ :=
  ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) -
    μ1 • (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (U - padInit f))
theorem auxVelocity_def {M N : ℕ} (ht : Fin M → ℝ) (Dtj : Matrix (Fin M) (Fin M) ℝ)
    (μ1 : ℝ) (f : Fin N → ℝ) (U : Fin M × Fin N → ℝ) :
    auxVelocity ht Dtj μ1 f U = ((Dtj ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) -
      μ1 • (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        (U - padInit f)) := rfl

/-- Auxiliary first-order-in-time space-time wave system. -/
@[expose, nolint defsWithUnderscore]
def IsFullyDiscreteAuxSol {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR μ1 μ3 : ℝ) (f g : Fin N → ℝ)
    (Sbar U V : Fin M × Fin N → ℝ) : Prop :=
  V = auxVelocity ht Dtj μ1 f U ∧
  ((Dti ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ V) +
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ V) =
    (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) +
    μ3 • (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (V - padInit g)) +
    Sbar

theorem isFullyDiscreteAuxSol_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR μ1 μ3 : ℝ) (f g : Fin N → ℝ)
    (Sbar U V : Fin M × Fin N → ℝ) :
    IsFullyDiscreteAuxSol ht wx c σ Dti Dtj Dmx αL βL αR βR μ1 μ3 f g Sbar U V =
      (V = auxVelocity ht Dtj μ1 f U ∧
      ((Dti ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ V) +
        (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ V) =
        (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) +
        μ3 • (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ (V - padInit g)) +
        Sbar) := rfl

/-- Equivalence between the second-order fully discrete forward equation and the auxiliary
first-order-in-time system when $\mu_2 = \mu_1$ and $\mu_4 = -\mu_1\mu_3$. -/
theorem fullyDiscreteForward_iff_aux {M N : ℕ} (ht : Fin M → ℝ) (_hht : ∀ k, ht k ≠ 0)
    (wx c σ : Fin N → ℝ) (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR μ1 μ2 μ3 μ4 : ℝ) (_hαL : αL ≠ 0) (_hαR : αR ≠ 0)
    (hμ2 : μ2 = μ1) (hμ4 : μ4 = -(μ1 * μ3)) (f g : Fin N → ℝ) (Sbar U : Fin M × Fin N → ℝ) :
    IsFullyDiscreteForwardSol ht wx c σ Dti Dtj Dmx αL βL αR βR μ1 μ2 μ3 μ4 f g Sbar U ↔
      IsFullyDiscreteAuxSol ht wx c σ Dti Dtj Dmx αL βL αR βR μ1 μ3 f g Sbar U
        (auxVelocity ht Dtj μ1 f U) := by
  let Idx : Matrix (Fin N) (Fin N) ℝ := 1
  let Idt : Matrix (Fin M) (Fin M) ℝ := 1
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  let HinvE1 := diagInv ht * projFirst M
  have h1 : (Dti ⊗ₖ Idx) *ᵥ ((Dtj ⊗ₖ Idx) *ᵥ U) = ((Dti * Dtj) ⊗ₖ Idx) *ᵥ U := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h2 : (Dti ⊗ₖ Idx) *ᵥ ((HinvE1 ⊗ₖ Idx) *ᵥ (U - padInit f)) =
      ((Dti * HinvE1) ⊗ₖ Idx) *ᵥ (U - padInit f) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h3 : (Idt ⊗ₖ σB) *ᵥ ((Dtj ⊗ₖ Idx) *ᵥ U) = (Dtj ⊗ₖ σB) *ᵥ U := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h4 : (Idt ⊗ₖ σB) *ᵥ ((HinvE1 ⊗ₖ Idx) *ᵥ (U - padInit f)) =
      (HinvE1 ⊗ₖ σB) *ᵥ (U - padInit f) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h5 : (HinvE1 ⊗ₖ Idx) *ᵥ ((HinvE1 ⊗ₖ Idx) *ᵥ (U - padInit f)) =
      ((HinvE1 * HinvE1) ⊗ₖ Idx) *ᵥ (U - padInit f) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  dsimp only [Idx, Idt, σB, HinvE1] at h1 h2 h3 h4 h5
  rw [isFullyDiscreteForwardSol_def, isFullyDiscreteAuxSol_def, fullyDiscreteSAT_def,
    auxVelocity_def, hμ2, hμ4]
  simp only [true_and, Matrix.mulVec_sub, Matrix.mulVec_smul, smul_sub, smul_smul]
  have h2' : ∀ W : Fin M × Fin N → ℝ,
      (Dti ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W) =
      ((Dti * (diagInv ht * projFirst M)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W := fun W ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h4' : ∀ W : Fin M × Fin N → ℝ,
      ((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ
        (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W) =
      ((diagInv ht * projFirst M) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ W := fun W ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have h5' : ∀ W : Fin M × Fin N → ℝ,
      ((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W) =
      (((diagInv ht * projFirst M) * (diagInv ht * projFirst M)) ⊗ₖ
        (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ W := fun W ↦ by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  rw [h1, h3, h2' U, h2' (padInit f), h4' U, h4' (padInit f), h5' U, h5' (padInit f)]
  constructor <;> intro h <;> ext ki <;> have hki := congrFun h ki <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hki ⊢ <;> linarith

end FullyDiscreteFormulation

/-! ### Section 4: Fully Discrete Energy, Lemma 2, and Theorems 9–10 (Eqs. (44)–(48)) -/

section FullyDiscreteEnergy

/-- Fully discrete energy $\mathcal{E}_k$, where $k = 0$ gives the initial data energy
$\mathcal{E}_0$ and $1 \le k \le M$ gives the energy at time index $k - 1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteEnergy {M N : ℕ} (wx c : Fin N → ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) (U V : Fin M × Fin N → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) * (weightedNormSq wx (diagInv c *ᵥ g) + weightedNormSq wx (Dmx *ᵥ f))
  else if hk : k - 1 < M then
    (1 / 2 : ℝ) * (weightedNormSq wx (diagInv c *ᵥ timeSlice V ⟨k - 1, hk⟩) +
      weightedNormSq wx (Dmx *ᵥ timeSlice U ⟨k - 1, hk⟩))
  else 0

theorem fullyDiscreteEnergy_zero {M N : ℕ} (wx c : Fin N → ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) (U V : Fin M × Fin N → ℝ) :
    fullyDiscreteEnergy wx c Dmx f g U V 0 =
      (1 / 2 : ℝ) * (weightedNormSq wx (diagInv c *ᵥ g) + weightedNormSq wx (Dmx *ᵥ f)) := by
  simp [fullyDiscreteEnergy]

theorem fullyDiscreteEnergy_of_pos {M N : ℕ} (wx c : Fin N → ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (f g : Fin N → ℝ) (U V : Fin M × Fin N → ℝ) {k : ℕ} (hk0 : k ≠ 0) (hkM : k - 1 < M) :
    fullyDiscreteEnergy wx c Dmx f g U V k =
      (1 / 2 : ℝ) * (weightedNormSq wx (diagInv c *ᵥ timeSlice V ⟨k - 1, hkM⟩) +
        weightedNormSq wx (Dmx *ᵥ timeSlice U ⟨k - 1, hkM⟩)) := by
  simp [fullyDiscreteEnergy, hk0, hkM]

theorem fullyDiscreteEnergy_zero_nonneg {M N : ℕ} {wx : Fin N → ℝ} (hwx : ∀ i, 0 ≤ wx i)
    (c : Fin N → ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ) (f g : Fin N → ℝ) (U V : Fin M × Fin N → ℝ) :
    0 ≤ fullyDiscreteEnergy wx c Dmx f g U V 0 := by
  rw [fullyDiscreteEnergy_zero]
  exact mul_nonneg (by norm_num)
    (add_nonneg (weightedNormSq_nonneg hwx _) (weightedNormSq_nonneg hwx _))

/-- Boundary dissipation term
$\mathrm{BT}_{hk} = \frac{\beta_R}{\alpha_R} V_{kN}^2 - \frac{\beta_L}{\alpha_L} V_{k1}^2$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteBT {N : ℕ} (αL βL αR βR : ℝ) (Vk : Fin N → ℝ) : ℝ :=
  if hN : 0 < N then
    (βR / αR) * (Vk ⟨N - 1, by omega⟩) ^ 2 - (βL / αL) * (Vk ⟨0, hN⟩) ^ 2
  else 0
theorem fullyDiscreteBT_def {N : ℕ} (αL βL αR βR : ℝ) (Vk : Fin N → ℝ) :
    fullyDiscreteBT αL βL αR βR Vk =
      if hN : 0 < N then
        (βR / αR) * (Vk ⟨N - 1, by omega⟩) ^ 2 - (βL / αL) * (Vk ⟨0, hN⟩) ^ 2
      else 0 := rfl

theorem fullyDiscreteBT_nonneg {N : ℕ} {αL βL αR βR : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR) (Vk : Fin N → ℝ) :
    0 ≤ fullyDiscreteBT αL βL αR βR Vk := by
  rw [fullyDiscreteBT_def]; split_ifs with hN
  · have h1 : 0 ≤ (βR / αR) * (Vk ⟨N - 1, by omega⟩) ^ 2 := by
      rw [show βR / αR = (αR * βR) / αR ^ 2 by field_simp [hαR]]
      exact mul_nonneg (div_nonneg hR (sq_nonneg _)) (sq_nonneg _)
    have h2 : 0 ≤ -(βL / αL) * (Vk ⟨0, hN⟩) ^ 2 := by
      rw [show -(βL / αL) = (-αL * βL) / αL ^ 2 by field_simp [hαL]]
      exact mul_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
    linarith
  · exact le_rfl

private theorem complete_square_init {N : ℕ} (w : Fin N → ℝ) (μ : ℝ) (hμ : 2 * μ + 1 ≠ 0)
    (a b : Fin N → ℝ) :
    -(1 / 2 : ℝ) * weightedNormSq w a - μ * weightedInner w a (a - b) =
      -(1 / 2 : ℝ) * (2 * μ + 1) * weightedNormSq w (a - (μ / (2 * μ + 1)) • b) +
        (1 / 2 : ℝ) * (μ ^ 2 / (2 * μ + 1)) * weightedNormSq w b := by
  rw [weightedInner_sub_right, weightedNormSq_def, weightedNormSq_def, weightedNormSq_def,
    weightedInner_sub_left, weightedInner_sub_right, weightedInner_sub_right,
    weightedInner_smul_left, weightedInner_smul_right, weightedInner_smul_left,
    weightedInner_smul_right, weightedInner_symm w b a]
  generalize weightedInner w a a = aa; generalize weightedInner w a b = ab
  generalize weightedInner w b b = bb
  field_simp [hμ]; ring

/-- Exact fully discrete space-time energy identity, where
$H_t = \mathrm{diag}(h_1 \Delta t, \dots, h_M \Delta t)$ with positive temporal weights
$h_k \Delta t > 0$. -/
theorem fullyDiscrete_energy_identity {M N px : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {Δt : ℝ} {xx wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hht : ∀ k, 0 < h k * Δt)
    {Dpx Dmx : Matrix (Fin N) (Fin N) ℝ} {Dti Dtj : Matrix (Fin M) (Fin M) ℝ}
    (hx : IsDPSBPOperator (polySubspace px) xx wx Dpx Dmx)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR μ1 μ2 μ3 μ4 : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hμ1 : 2 * μ1 + 1 ≠ 0) (hμ3 : 2 * μ3 + 1 ≠ 0) (hμ2 : μ2 = μ1) (hμ4 : μ4 = -(μ1 * μ3))
    {f g : Fin N → ℝ} {Sbar U : Fin M × Fin N → ℝ}
    (hsol : IsFullyDiscreteForwardSol (fun k ↦ h k * Δt) wx c σ Dti Dtj Dmx αL βL αR βR
      μ1 μ2 μ3 μ4 f g Sbar U) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let V := auxVelocity ht Dtj μ1 f U
    let Mx := Dmxᵀ * Matrix.diagonal wx * Dmx
    let Mc := diagInvSq c * Matrix.diagonal wx
    fullyDiscreteEnergy wx c Dmx f g U V M +
      ∑ k : Fin M, h k *
        (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
          fullyDiscreteBT αL βL αR βR (timeSlice V k)) * Δt +
      (1 / 2 : ℝ) * (U ⬝ᵥ ((timeSOp ht Dtj ⊗ₖ Mx) *ᵥ U)) +
      (1 / 2 : ℝ) * (V ⬝ᵥ ((timeSOp ht Dti ⊗ₖ Mc) *ᵥ V)) =
    ∑ k : Fin M, h k *
        weightedInner wx (diagInv c *ᵥ timeSlice V k) (diagInv c *ᵥ timeSlice Sbar k) * Δt +
      (1 / 2 : ℝ) * (2 * μ1 + 1) *
        weightedNormSq wx (Dmx *ᵥ (timeSlice U ⟨0, by omega⟩ - (μ1 / (2 * μ1 + 1)) • f)) -
      (1 / 2 : ℝ) * (μ1 ^ 2 / (2 * μ1 + 1)) * weightedNormSq wx (Dmx *ᵥ f) +
      (1 / 2 : ℝ) * (2 * μ3 + 1) *
        weightedNormSq wx (diagInv c *ᵥ (timeSlice V ⟨0, by omega⟩ - (μ3 / (2 * μ3 + 1)) • g)) -
      (1 / 2 : ℝ) * (μ3 ^ 2 / (2 * μ3 + 1)) * weightedNormSq wx (diagInv c *ᵥ g) := by
  intro ht V Mx Mc
  have hht_ne : ∀ k, ht k ≠ 0 := fun k ↦ (hht k).ne'
  have haux := (fullyDiscreteForward_iff_aux ht hht_ne wx c σ Dti Dtj Dmx αL βL αR βR
    μ1 μ2 μ3 μ4 hαL hαR hμ2 hμ4 f g Sbar U).mp hsol
  have hMpos : 0 < M := by omega
  have hNpos : 0 < N := by omega
  have hwx_ne : ∀ i, wx i ≠ 0 := fun i ↦ (hx.weight_pos i).ne'
  let Ht := Matrix.diagonal ht
  let Hx := Matrix.diagonal wx
  let Idx : Matrix (Fin N) (Fin N) ℝ := 1
  let Idt : Matrix (Fin M) (Fin M) ℝ := 1
  have hHt_inv : Ht * diagInv ht = Idt := diagonal_mul_diagInv hht_ne
  have hHx_inv : Hx * diagInv wx = Idx := diagonal_mul_diagInv hwx_ne
  have hMx_symm : Mxᵀ = Mx := by
    simp [Mx, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hMc_symm : Mcᵀ = Mc := by
    simp [Mc, diagInvSq_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_transpose]
  have h_time_quad : ∀ (Dt : Matrix (Fin M) (Fin M) ℝ) (B : Matrix (Fin N) (Fin N) ℝ)
      (hB : Bᵀ = B) (W : Fin M × Fin N → ℝ),
      W ⬝ᵥ (((Ht * Dt) ⊗ₖ B) *ᵥ W) = (1 / 2 : ℝ) * (W ⬝ᵥ ((timeSOp ht Dt ⊗ₖ B) *ᵥ W)) +
        (1 / 2 : ℝ) * (timeSlice W ⟨M - 1, by omega⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨M - 1, by omega⟩)) -
        (1 / 2 : ℝ) * (timeSlice W ⟨0, hMpos⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨0, hMpos⟩)) :=
      fun Dt B hB W ↦ by
    have hQt : Ht * Dt = shiftedStiffness ht Dt + ((1 / 2 : ℝ) • sbpBoundaryOp M) := by
      simp [Ht, shiftedStiffness_def, stiffnessMatrix_def]
    have hS_split : W ⬝ᵥ ((timeSOp ht Dt ⊗ₖ B) *ᵥ W) =
        2 * (W ⬝ᵥ ((shiftedStiffness ht Dt ⊗ₖ B) *ᵥ W)) := by
      rw [timeSOp_def, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add]
      have htr : W ⬝ᵥ (((shiftedStiffness ht Dt)ᵀ ⊗ₖ B) *ᵥ W) =
          W ⬝ᵥ ((shiftedStiffness ht Dt ⊗ₖ B) *ᵥ W) := by
        calc W ⬝ᵥ (((shiftedStiffness ht Dt)ᵀ ⊗ₖ B) *ᵥ W)
            = W ⬝ᵥ ((shiftedStiffness ht Dt ⊗ₖ B)ᵀ *ᵥ W) := by
                rw [Matrix.transpose_kronecker, hB]
          _ = ((shiftedStiffness ht Dt ⊗ₖ B) *ᵥ W) ⬝ᵥ W := by
                rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
          _ = W ⬝ᵥ ((shiftedStiffness ht Dt ⊗ₖ B) *ᵥ W) := dotProduct_comm _ _
      linarith
    have hbnd : W ⬝ᵥ ((sbpBoundaryOp M ⊗ₖ B) *ᵥ W) =
        timeSlice W ⟨M - 1, by omega⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨M - 1, by omega⟩) -
        timeSlice W ⟨0, hMpos⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨0, hMpos⟩) := by
      rw [sbpBoundaryOp_eq_projLast_sub_projFirst hM, kronecker_sub_left, Matrix.sub_mulVec,
        dotProduct_sub]
      have hL_term : W ⬝ᵥ ((projLast M ⊗ₖ B) *ᵥ W) =
          timeSlice W ⟨M - 1, by omega⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨M - 1, by omega⟩) := by
        rw [dotProduct_kronecker_mulVec]
        rw [Finset.sum_eq_single ⟨M - 1, by omega⟩ (fun k _ hk ↦ by
            have hne : (k : ℕ) ≠ M - 1 := fun h ↦ hk (Fin.ext h)
            simp [projLast_apply, hne])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        rw [Finset.sum_eq_single ⟨M - 1, by omega⟩ (fun l _ hl ↦ by
            have hne : (l : ℕ) ≠ M - 1 := fun h ↦ hl (Fin.ext h)
            simp [projLast_apply, hne])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [projLast_apply]
      have hF_term : W ⬝ᵥ ((projFirst M ⊗ₖ B) *ᵥ W) =
          timeSlice W ⟨0, hMpos⟩ ⬝ᵥ (B *ᵥ timeSlice W ⟨0, hMpos⟩) := by
        rw [dotProduct_kronecker_mulVec]
        rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun k _ hk ↦ by
            simp [projFirst_apply, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun l _ hl ↦ by
            simp [projFirst_apply, show l.1 ≠ 0 from fun h ↦ hl (Fin.ext h)])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp [projFirst_apply]
      rw [hL_term, hF_term]
    rw [hQt, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Matrix.smul_kronecker,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, hS_split, hbnd]; ring
  have h1 : U ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ V) =
      U ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ
        (((Dtj ⊗ₖ Idx) *ᵥ U) - μ1 • (((diagInv ht * projFirst M) ⊗ₖ Idx) *ᵥ (U - padInit f)))) :=
    congrArg (fun Z ↦ U ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ Z)) (by rw [← auxVelocity_def])
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one, ← Matrix.mul_assoc,
    hHt_inv, Matrix.one_mul] at h1
  rw [h_time_quad Dtj Mx hMx_symm U] at h1
  have h1_init : U ⬝ᵥ ((projFirst M ⊗ₖ Mx) *ᵥ (U - padInit f)) =
      weightedInner wx (Dmx *ᵥ timeSlice U ⟨0, hMpos⟩) (Dmx *ᵥ (timeSlice U ⟨0, hMpos⟩ - f)) := by
    rw [dotProduct_kronecker_mulVec]
    rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun k _ hk ↦ by
        simp [projFirst_apply, show k.1 ≠ 0 from fun h ↦ hk (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun l _ hl ↦ by
        simp [projFirst_apply, show l.1 ≠ 0 from fun h ↦ hl (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [projFirst_apply, ↓reduceIte, mul_one, one_mul, timeSlice_sub, timeSlice_padInit,
      stdBasisFirst_apply, one_smul]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, weightedInner_eq_dotProduct]
  have hMx_norm : ∀ u : Fin N → ℝ, u ⬝ᵥ (Mx *ᵥ u) = weightedNormSq wx (Dmx *ᵥ u) := fun u ↦ by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, weightedNormSq_def, weightedInner_eq_dotProduct]
  rw [h1_init, hMx_norm, hMx_norm] at h1
  have h2 := congrArg (fun Z ↦ V ⬝ᵥ ((Ht ⊗ₖ Mc) *ᵥ Z)) haux.2
  change V ⬝ᵥ ((Ht ⊗ₖ Mc) *ᵥ (((Dti ⊗ₖ Idx) *ᵥ V) +
      ((Idt ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ V))) =
    V ⬝ᵥ ((Ht ⊗ₖ Mc) *ᵥ (((Idt ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) +
      μ3 • (((diagInv ht * projFirst M) ⊗ₖ Idx) *ᵥ (V - padInit g)) + Sbar)) at h2
  rw [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add,
    dotProduct_add, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    ← Matrix.mul_assoc Ht (diagInv ht), hHt_inv, Matrix.one_mul] at h2
  rw [h_time_quad Dti Mc hMc_symm V] at h2
  have hMc_inner : ∀ u v : Fin N → ℝ,
      u ⬝ᵥ (Mc *ᵥ v) = weightedInner wx (diagInv c *ᵥ u) (diagInv c *ᵥ v) := fun u v ↦ by
    have hMc_diag : Mc = Matrix.diagonal fun i ↦ (c i ^ 2)⁻¹ * wx i := by
      simp [Mc, diagInvSq_def, Matrix.diagonal_mul_diagonal]
    rw [hMc_diag, dotProduct, weightedInner_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.mulVec_diagonal, diagInv_mulVec]; field_simp [hc i]
  have hMc_norm : ∀ v : Fin N → ℝ,
      v ⬝ᵥ (Mc *ᵥ v) = weightedNormSq wx (diagInv c *ᵥ v) := fun v ↦ by
    rw [weightedNormSq_def, hMc_inner]
  have hMc_σB : Mc * (diagSq σ + semiDiscreteB wx c αL βL αR βR) =
      diagInvSq c * Matrix.diagonal wx * diagSq σ +
        ((βR / αR) • projLast N - (βL / αL) • projFirst N) := by
    have hdiag_comm : Mc * (diagInv wx * diagSq c) = Idx := by
      ext i j
      simp only [Mc, diagInvSq_def, diagInv_def, diagSq_def,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Idx, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hwx_ne i, hc i]
      · simp [hij]
    rw [Matrix.mul_add, semiDiscreteB_def, ← Matrix.mul_assoc Mc, hdiag_comm, Matrix.one_mul]
  have hMc_Dxx : Mc * (diagSq c * semiDiscreteDxx wx Dmx) = -Mx := by
    have hdiag_comm : Mc * diagSq c * diagInv wx = Idx := by
      ext i j
      simp only [Mc, diagInvSq_def, diagSq_def, diagInv_def,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Idx, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]; field_simp [hwx_ne i, hc i]
      · simp [hij]
    rw [semiDiscreteDxx_def, Matrix.mul_neg, Matrix.mul_neg]
    congr 1
    calc Mc * (diagSq c * (diagInv wx * Dmxᵀ * Matrix.diagonal wx * Dmx))
        = (Mc * diagSq c * diagInv wx) * (Dmxᵀ * Matrix.diagonal wx * Dmx) := by
            simp only [Matrix.mul_assoc]
      _ = Idx * (Dmxᵀ * Matrix.diagonal wx * Dmx) := by rw [hdiag_comm]
      _ = Mx := by simp [Mx, Idx, Matrix.mul_assoc]
  have h_damp_bt : V ⬝ᵥ ((Ht ⊗ₖ (Mc * (diagSq σ + semiDiscreteB wx c αL βL αR βR))) *ᵥ V) =
      ∑ k : Fin M, h k *
        (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
          fullyDiscreteBT αL βL αR βR (timeSlice V k)) * Δt := by
    rw [dotProduct_kronecker_mulVec]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ht, hl.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [Ht, ht, Matrix.diagonal_apply, ↓reduceIte, hMc_σB, Matrix.add_mulVec, dotProduct_add]
    have hterm_eq : timeSlice V k ⬝ᵥ ((diagInvSq c * Matrix.diagonal wx * diagSq σ) *ᵥ
        timeSlice V k) + timeSlice V k ⬝ᵥ (((βR / αR) • projLast N - (βL / αL) • projFirst N) *ᵥ
        timeSlice V k) = weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
        fullyDiscreteBT αL βL αR βR (timeSlice V k) := by
      congr 1
      · have hdiag : diagInvSq c * Matrix.diagonal wx * diagSq σ =
            Matrix.diagonal fun i ↦ (c i ^ 2)⁻¹ * wx i * σ i ^ 2 := by
          simp [diagInvSq_def, diagSq_def, Matrix.diagonal_mul_diagonal]
        rw [hdiag, dotProduct, weightedNormSq_def, weightedInner_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.mulVec_diagonal, diagInv_mulVec]; field_simp [hc i]
      · rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
          dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          projLast_mulVec hNpos, projFirst_mulVec hNpos, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul, dotProduct_stdBasisLast hNpos, dotProduct_stdBasisFirst hNpos,
          fullyDiscreteBT_def]
        simp only [hNpos, ↓reduceDIte]; ring
    rw [hterm_eq]; ring
  have h_stiff_cancel : V ⬝ᵥ ((Ht ⊗ₖ (Mc * (diagSq c * semiDiscreteDxx wx Dmx))) *ᵥ U) =
      -(U ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ V)) := by
    rw [hMc_Dxx, kronecker_neg_right, Matrix.neg_mulVec, dotProduct_neg]
    congr 1
    calc V ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ U)
        = ((Ht ⊗ₖ Mx)ᵀ *ᵥ V) ⬝ᵥ U := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      _ = ((Ht ⊗ₖ Mx) *ᵥ V) ⬝ᵥ U := by
            rw [Matrix.transpose_kronecker, hMx_symm, Matrix.diagonal_transpose]
      _ = U ⬝ᵥ ((Ht ⊗ₖ Mx) *ᵥ V) := dotProduct_comm _ _
  have h2_init : V ⬝ᵥ ((projFirst M ⊗ₖ Mc) *ᵥ (V - padInit g)) =
      weightedInner wx (diagInv c *ᵥ timeSlice V ⟨0, hMpos⟩)
        (diagInv c *ᵥ (timeSlice V ⟨0, hMpos⟩ - g)) := by
    rw [dotProduct_kronecker_mulVec]
    rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun k _ hk ↦ by
        simp [projFirst_apply, show (k : ℕ) ≠ 0 from fun h ↦ hk (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    rw [Finset.sum_eq_single ⟨0, hMpos⟩ (fun l _ hl ↦ by
        simp [projFirst_apply, show (l : ℕ) ≠ 0 from fun h ↦ hl (Fin.ext h)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp only [projFirst_apply, ↓reduceIte, mul_one, one_mul, timeSlice_sub, timeSlice_padInit,
      stdBasisFirst_apply, one_smul]
    exact hMc_inner _ _
  have h_src : V ⬝ᵥ ((Ht ⊗ₖ Mc) *ᵥ Sbar) =
      ∑ k : Fin M, h k *
        weightedInner wx (diagInv c *ᵥ timeSlice V k) (diagInv c *ᵥ timeSlice Sbar k) * Δt := by
    rw [dotProduct_kronecker_mulVec]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun l _ hl ↦ by simp [Ht, hl.symm])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [Ht, ht, Matrix.diagonal_apply, ↓reduceIte, hMc_inner]
    ring
  rw [hMc_norm, hMc_norm, h_damp_bt, h_stiff_cancel, h2_init, h_src] at h2
  have hcs1 := complete_square_init wx μ1 hμ1 (Dmx *ᵥ timeSlice U ⟨0, hMpos⟩) (Dmx *ᵥ f)
  have hcs3 := complete_square_init wx μ3 hμ3 (diagInv c *ᵥ timeSlice V ⟨0, hMpos⟩) (diagInv c *ᵥ g)
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub] at hcs1
  rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub] at hcs3
  rw [fullyDiscreteEnergy_of_pos wx c Dmx f g U V (by omega) (by omega)]
  linarith [h1, h2, hcs1, hcs3]

/-- Fully discrete space-time energy estimate under spatial DP-SBP, temporal upwind positivity,
and stability penalty parameters $\mu_1, \mu_3 < -1/2$, $\mu_2 = \mu_1$,
$\mu_4 = -\mu_1\mu_3$. -/
theorem fullyDiscrete_energy_lemma {M N px : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {Δt : ℝ} (hΔt : 0 < Δt) {xx wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hh : ∀ k, 0 < h k)
    {Dpx Dmx : Matrix (Fin N) (Fin N) ℝ} {Dti Dtj : Matrix (Fin M) (Fin M) ℝ}
    (hx : IsDPSBPOperator (polySubspace px) xx wx Dpx Dmx)
    (hup_i : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dti)
    (hup_j : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dtj)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR μ1 μ2 μ3 μ4 : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    (hμ1 : μ1 < -(1 / 2 : ℝ)) (hμ3 : μ3 < -(1 / 2 : ℝ)) (hμ2 : μ2 = μ1) (hμ4 : μ4 = -(μ1 * μ3))
    {f g : Fin N → ℝ} {Sbar U : Fin M × Fin N → ℝ}
    (hsol : IsFullyDiscreteForwardSol (fun k ↦ h k * Δt) wx c σ Dti Dtj Dmx αL βL αR βR
      μ1 μ2 μ3 μ4 f g Sbar U) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let V := auxVelocity ht Dtj μ1 f U
    let C := max (-μ1 ^ 2 / (2 * μ1 + 1)) (-μ3 ^ 2 / (2 * μ3 + 1))
    0 < C ∧ (∀ k : Fin M, 0 ≤ fullyDiscreteBT αL βL αR βR (timeSlice V k)) ∧
    fullyDiscreteEnergy wx c Dmx f g U V M +
      ∑ k : Fin M, h k *
        (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
          fullyDiscreteBT αL βL αR βR (timeSlice V k)) * Δt ≤
      C * fullyDiscreteEnergy wx c Dmx f g U V 0 +
      ∑ k : Fin M, h k *
        weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
        weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) * Δt := by
  intro ht V C
  have h2μ1 : 2 * μ1 + 1 < 0 := by linarith
  have h2μ3 : 2 * μ3 + 1 < 0 := by linarith
  have hwx : ∀ i, 0 ≤ wx i := fun i ↦ (hx.weight_pos i).le
  have hC1 : 0 < -μ1 ^ 2 / (2 * μ1 + 1) := div_pos_of_neg_of_neg (by nlinarith) h2μ1
  have hC3 : 0 < -μ3 ^ 2 / (2 * μ3 + 1) := div_pos_of_neg_of_neg (by nlinarith) h2μ3
  have hC_pos : 0 < C := lt_max_of_lt_left hC1
  have hbt_nn : ∀ k : Fin M, 0 ≤ fullyDiscreteBT αL βL αR βR (timeSlice V k) :=
    fun k ↦ fullyDiscreteBT_nonneg hαL hαR hL hR (timeSlice V k)
  have hid := fullyDiscrete_energy_identity hM hN (fun k ↦ mul_pos (hh k) hΔt) hx hc
    hαL hαR h2μ1.ne h2μ3.ne hμ2 hμ4 hsol
  dsimp only at hid
  let Mx := Dmxᵀ * Matrix.diagonal wx * Dmx
  let Mc := diagInvSq c * Matrix.diagonal wx
  have hq1 : 0 ≤ U ⬝ᵥ ((timeSOp ht Dtj ⊗ₖ Mx) *ᵥ U) :=
    quadForm_kronecker_nonneg_of_diag_inner hup_j hwx Dmx U
  have hq2 : 0 ≤ V ⬝ᵥ ((timeSOp ht Dti ⊗ₖ Mc) *ᵥ V) := by
    have hMc_eq : Mc = (diagInv c)ᵀ * Matrix.diagonal wx * diagInv c := by
      ext i j; simp only [Mc, diagInvSq_def, diagInv_def, Matrix.diagonal_transpose,
        Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij]; ring
    rw [hMc_eq]; exact quadForm_kronecker_nonneg_of_diag_inner hup_i hwx (diagInv c) V
  have hp1 : (1 / 2 : ℝ) * (2 * μ1 + 1) *
      weightedNormSq wx (Dmx *ᵥ (timeSlice U ⟨0, by omega⟩ - (μ1 / (2 * μ1 + 1)) • f)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (weightedNormSq_nonneg hwx _)
  have hp3 : (1 / 2 : ℝ) * (2 * μ3 + 1) *
      weightedNormSq wx (diagInv c *ᵥ (timeSlice V ⟨0, by omega⟩ - (μ3 / (2 * μ3 + 1)) • g)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (weightedNormSq_nonneg hwx _)
  have hinit_le : -(1 / 2 : ℝ) * (μ1 ^ 2 / (2 * μ1 + 1)) * weightedNormSq wx (Dmx *ᵥ f) -
      (1 / 2 : ℝ) * (μ3 ^ 2 / (2 * μ3 + 1)) * weightedNormSq wx (diagInv c *ᵥ g) ≤
      C * fullyDiscreteEnergy wx c Dmx f g U V 0 := by
    rw [fullyDiscreteEnergy_zero]
    have hm1 : -(1 / 2 : ℝ) * (μ1 ^ 2 / (2 * μ1 + 1)) ≤ C * (1 / 2 : ℝ) := by
      have hle : -μ1 ^ 2 / (2 * μ1 + 1) ≤ C := le_max_left _ _
      have heq : -(1 / 2 : ℝ) * (μ1 ^ 2 / (2 * μ1 + 1)) =
          (1 / 2 : ℝ) * (-μ1 ^ 2 / (2 * μ1 + 1)) := by ring
      linarith
    have hm3 : -(1 / 2 : ℝ) * (μ3 ^ 2 / (2 * μ3 + 1)) ≤ C * (1 / 2 : ℝ) := by
      have hle : -μ3 ^ 2 / (2 * μ3 + 1) ≤ C := le_max_right _ _
      have heq : -(1 / 2 : ℝ) * (μ3 ^ 2 / (2 * μ3 + 1)) =
          (1 / 2 : ℝ) * (-μ3 ^ 2 / (2 * μ3 + 1)) := by ring
      linarith
    nlinarith [weightedNormSq_nonneg hwx (Dmx *ᵥ f), weightedNormSq_nonneg hwx (diagInv c *ᵥ g)]
  have hsrc_le : ∑ k : Fin M, h k *
      weightedInner wx (diagInv c *ᵥ timeSlice V k) (diagInv c *ᵥ timeSlice Sbar k) * Δt ≤
      ∑ k : Fin M, h k * weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
        weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) * Δt := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hcs := weightedInner_le_mul hwx
      (diagInv c *ᵥ timeSlice V k) (diagInv c *ᵥ timeSlice Sbar k)
    have hhk : 0 ≤ h k * Δt := mul_nonneg (hh k).le hΔt.le
    calc h k * weightedInner wx (diagInv c *ᵥ timeSlice V k)
            (diagInv c *ᵥ timeSlice Sbar k) * Δt
        = (h k * Δt) * weightedInner wx (diagInv c *ᵥ timeSlice V k)
            (diagInv c *ᵥ timeSlice Sbar k) := by ring
      _ ≤ (h k * Δt) * (weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
          weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) :=
          mul_le_mul_of_nonneg_left hcs hhk
      _ = h k * weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
          weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) * Δt := by ring
  refine ⟨hC_pos, hbt_nn, ?_⟩; linarith

/-- Homogeneous fully discrete energy stability bound when $\bar{\mathbf{S}} = \mathbf{0}$. -/
theorem fullyDiscrete_energy_conservation_bound {M N px : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {Δt : ℝ} (hΔt : 0 < Δt) {xx wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hh : ∀ k, 0 < h k)
    {Dpx Dmx : Matrix (Fin N) (Fin N) ℝ} {Dti Dtj : Matrix (Fin M) (Fin M) ℝ}
    (hx : IsDPSBPOperator (polySubspace px) xx wx Dpx Dmx)
    (hup_i : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dti)
    (hup_j : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dtj)
    (hc : ∀ i, c i ≠ 0) {αL βL αR βR μ1 μ2 μ3 μ4 : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    (hμ1 : μ1 < -(1 / 2 : ℝ)) (hμ3 : μ3 < -(1 / 2 : ℝ)) (hμ2 : μ2 = μ1) (hμ4 : μ4 = -(μ1 * μ3))
    {f g : Fin N → ℝ} {U : Fin M × Fin N → ℝ}
    (hsol : IsFullyDiscreteForwardSol (fun k ↦ h k * Δt) wx c σ Dti Dtj Dmx αL βL αR βR
      μ1 μ2 μ3 μ4 f g 0 U) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let V := auxVelocity ht Dtj μ1 f U
    let C := max (-μ1 ^ 2 / (2 * μ1 + 1)) (-μ3 ^ 2 / (2 * μ3 + 1))
    0 < C ∧ (∀ k : Fin M, 0 ≤ fullyDiscreteBT αL βL αR βR (timeSlice V k)) ∧
    fullyDiscreteEnergy wx c Dmx f g U V M +
      ∑ k : Fin M, h k *
        (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
          fullyDiscreteBT αL βL αR βR (timeSlice V k)) * Δt ≤
      C * fullyDiscreteEnergy wx c Dmx f g U V 0 := by
  intro ht V C
  obtain ⟨hC, hbt_nn, hlem⟩ := fullyDiscrete_energy_lemma hM hN hΔt hh hx hup_i hup_j hc hαL hαR
    hL hR hμ1 hμ3 hμ2 hμ4 hsol
  have hzero : ∑ k : Fin M, h k * weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
      weightedNorm wx (diagInv c *ᵥ timeSlice (0 : Fin M × Fin N → ℝ) k) * Δt = 0 := by
    simp [weightedNorm_def, weightedNormSq_def, weightedInner_def]
  rw [hzero, add_zero] at hlem; exact ⟨hC, hbt_nn, hlem⟩

/-- Damped fully discrete energy stability bound when $\boldsymbol{\sigma} \neq \mathbf{0}$ with
$\delta = 2 \min_i \sigma(x_i)^2 > 0$. -/
theorem fullyDiscrete_energy_damped_bound {M N px : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {Δt : ℝ} (hΔt : 0 < Δt) {xx wx c σ : Fin N → ℝ} {h : Fin M → ℝ} (hh : ∀ k, 0 < h k)
    {Dpx Dmx : Matrix (Fin N) (Fin N) ℝ} {Dti Dtj : Matrix (Fin M) (Fin M) ℝ}
    (hx : IsDPSBPOperator (polySubspace px) xx wx Dpx Dmx)
    (hup_i : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dti)
    (hup_j : IsTimeUpwindOperator (fun k ↦ h k * Δt) Dtj)
    (hc : ∀ i, c i ≠ 0) (hσ : ∀ i, σ i ≠ 0)
    {αL βL αR βR μ1 μ2 μ3 μ4 : ℝ} (hαL : αL ≠ 0) (hαR : αR ≠ 0)
    (hL : αL * βL ≤ 0) (hR : 0 ≤ αR * βR)
    (hμ1 : μ1 < -(1 / 2 : ℝ)) (hμ3 : μ3 < -(1 / 2 : ℝ)) (hμ2 : μ2 = μ1) (hμ4 : μ4 = -(μ1 * μ3))
    {f g : Fin N → ℝ} {Sbar U : Fin M × Fin N → ℝ}
    (hsol : IsFullyDiscreteForwardSol (fun k ↦ h k * Δt) wx c σ Dti Dtj Dmx αL βL αR βR
      μ1 μ2 μ3 μ4 f g Sbar U) :
    let ht : Fin M → ℝ := fun k ↦ h k * Δt
    let V := auxVelocity ht Dtj μ1 f U
    let C := max (-μ1 ^ 2 / (2 * μ1 + 1)) (-μ3 ^ 2 / (2 * μ3 + 1))
    let δ := 2 * sInf (Set.range fun i ↦ σ i ^ 2)
    0 < C ∧ 0 < δ ∧
    fullyDiscreteEnergy wx c Dmx f g U V M +
      ∑ k : Fin M, fullyDiscreteBT αL βL αR βR (timeSlice V k) * h k * Δt ≤
      C * fullyDiscreteEnergy wx c Dmx f g U V 0 +
      (1 / (2 * δ)) *
        ∑ k : Fin M, h k * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k) * Δt := by
  intro ht V C δ
  have hNpos : 0 < N := by omega
  have hwx : ∀ i, 0 ≤ wx i := fun i ↦ (hx.weight_pos i).le
  have hsInf_pos : 0 < sInf (Set.range fun i ↦ σ i ^ 2) := by
    obtain ⟨i0, _, hi0⟩ := (Finset.univ : Finset (Fin N)).exists_min_image
      (fun i ↦ σ i ^ 2) ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (hσ i0)) (le_csInf
      ⟨σ ⟨0, hNpos⟩ ^ 2, ⟨⟨0, hNpos⟩, rfl⟩⟩ (by rintro _ ⟨i, rfl⟩; exact hi0 i (Finset.mem_univ i)))
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨hC_pos, _, hlem⟩ := fullyDiscrete_energy_lemma hM hN hΔt hh hx hup_i hup_j hc hαL hαR
    hL hR hμ1 hμ3 hμ2 hμ4 hsol
  have hstep : ∀ k : Fin M,
      h k * weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
        weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) * Δt ≤
      h k * weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) * Δt +
        (1 / (2 * δ)) * (h k * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k) * Δt) := fun k ↦ by
    have hσ_lb : (δ / 2) * weightedNormSq wx (diagInv c *ᵥ timeSlice V k) ≤
        weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) := by
      rw [weightedNormSq_def, weightedInner_def, weightedNormSq_def, weightedInner_def,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsi : δ / 2 ≤ σ i ^ 2 := by
        have hle := csInf_le (Set.finite_range (fun j : Fin N ↦ σ j ^ 2)).bddBelow ⟨i, rfl⟩
        dsimp only [δ]; linarith
      simp only [diagInv_mulVec, Matrix.mulVec_diagonal]
      have hnonneg : 0 ≤ wx i * ((c i)⁻¹ * timeSlice V k i * ((c i)⁻¹ * timeSlice V k i)) :=
        mul_nonneg (hwx i) (mul_self_nonneg _)
      calc (δ / 2) * (wx i * ((c i)⁻¹ * timeSlice V k i * ((c i)⁻¹ * timeSlice V k i)))
          ≤ σ i ^ 2 * (wx i * ((c i)⁻¹ * timeSlice V k i * ((c i)⁻¹ * timeSlice V k i))) :=
            mul_le_mul_of_nonneg_right hsi hnonneg
        _ = wx i * ((c i)⁻¹ * (σ i * timeSlice V k i) * ((c i)⁻¹ * (σ i * timeSlice V k i))) := by
            ring
    have hyoung : weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
        weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ≤
        (δ / 2) * weightedNormSq wx (diagInv c *ᵥ timeSlice V k) +
          (1 / (2 * δ)) * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k) := by
      have hvsq : weightedNorm wx (diagInv c *ᵥ timeSlice V k) ^ 2 =
          weightedNormSq wx (diagInv c *ᵥ timeSlice V k) := by
        rw [weightedNorm_def, Real.sq_sqrt (weightedNormSq_nonneg hwx _)]
      have hssq : weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2 =
          weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k) := by
        rw [weightedNorm_def, Real.sq_sqrt (weightedNormSq_nonneg hwx _)]
      rw [← hvsq, ← hssq]
      have hsq : 0 ≤ (Real.sqrt δ * weightedNorm wx (diagInv c *ᵥ timeSlice V k) -
          (1 / Real.sqrt δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) ^ 2 := sq_nonneg _
      have hsq_rt : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ_pos.le
      have hmul_rt : Real.sqrt δ * (1 / Real.sqrt δ) = 1 :=
        mul_one_div_cancel (Real.sqrt_pos.mpr hδ_pos).ne'
      have hinv_rt : (1 / Real.sqrt δ) ^ 2 = 1 / δ := by rw [one_div_pow, hsq_rt]
      have hexp : (Real.sqrt δ * weightedNorm wx (diagInv c *ᵥ timeSlice V k) -
          (1 / Real.sqrt δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) ^ 2 =
          δ * weightedNorm wx (diagInv c *ᵥ timeSlice V k) ^ 2 -
          2 * (weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
            weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) +
          (1 / δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2 := by
        calc (Real.sqrt δ * weightedNorm wx (diagInv c *ᵥ timeSlice V k) -
              (1 / Real.sqrt δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) ^ 2
            = Real.sqrt δ ^ 2 * weightedNorm wx (diagInv c *ᵥ timeSlice V k) ^ 2 -
              2 * (Real.sqrt δ * (1 / Real.sqrt δ)) *
                (weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
                  weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) +
              (1 / Real.sqrt δ) ^ 2 * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2 := by
              ring
          _ = δ * weightedNorm wx (diagInv c *ᵥ timeSlice V k) ^ 2 -
              2 * (weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
                weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) +
              (1 / δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2 := by
              rw [hsq_rt, hmul_rt, hinv_rt, mul_one]
      have hdiv : (1 : ℝ) / (2 * δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2 =
          (1 / 2 : ℝ) * ((1 / δ) * weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) ^ 2) := by ring
      linarith
    have hhk : 0 ≤ h k * Δt := mul_nonneg (hh k).le hΔt.le
    calc h k * weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
          weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k) * Δt
        = (h k * Δt) * (weightedNorm wx (diagInv c *ᵥ timeSlice V k) *
            weightedNorm wx (diagInv c *ᵥ timeSlice Sbar k)) := by ring
      _ ≤ (h k * Δt) * ((δ / 2) * weightedNormSq wx (diagInv c *ᵥ timeSlice V k) +
            (1 / (2 * δ)) * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k)) :=
          mul_le_mul_of_nonneg_left hyoung hhk
      _ ≤ (h k * Δt) * (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
            (1 / (2 * δ)) * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k)) := by
          gcongr
      _ = h k * weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) * Δt +
            (1 / (2 * δ)) * (h k * weightedNormSq wx (diagInv c *ᵥ timeSlice Sbar k) * Δt) := by
          ring
  have hsum_step := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hstep k
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_step
  have hsplit : ∑ k : Fin M, h k *
      (weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) +
        fullyDiscreteBT αL βL αR βR (timeSlice V k)) * Δt =
      (∑ k : Fin M, h k *
        weightedNormSq wx (diagInv c *ᵥ (Matrix.diagonal σ *ᵥ timeSlice V k)) * Δt) +
      (∑ k : Fin M, fullyDiscreteBT αL βL αR βR (timeSlice V k) * h k * Δt) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit] at hlem
  refine ⟨hC_pos, hδ_pos, ?_⟩; linarith

end FullyDiscreteEnergy

/-! ### Section 5: Penalized Time Operators and Non-Vacuity Witness (Eqs. (49)–(50)) -/

section PenalizedTimeFormulation

/-- Penalized time derivative operator $\widetilde{D}_t^{(j)} = D_t^{(j)} + H_t^{-1} e_1 e_1^\top$
for the stable parameter choice $\mu_1 = \mu_3 = -1$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def penalizedTimeOp {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) :
    Matrix (Fin M) (Fin M) ℝ :=
  Dt + diagInv ht * projFirst M
theorem penalizedTimeOp_def {M : ℕ} (ht : Fin M → ℝ) (Dt : Matrix (Fin M) (Fin M) ℝ) :
    penalizedTimeOp ht Dt = Dt + diagInv ht * projFirst M := rfl

/-- Compact initial-data forcing $\widetilde{\mathrm{SAT}}$ for the penalized-time formulation. -/
@[expose, nolint defsWithUnderscore]
noncomputable def fullyDiscreteTildeSAT {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR : ℝ) (f g : Fin N → ℝ) : Fin M × Fin N → ℝ :=
  (((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
    padInit f) +
  (((diagInv ht * projFirst M) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ padInit f) +
  (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit g)

theorem fullyDiscreteTildeSAT_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti : Matrix (Fin M) (Fin M) ℝ) (αL βL αR βR : ℝ) (f g : Fin N → ℝ) :
    fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g =
      (((penalizedTimeOp ht Dti * (diagInv ht * projFirst M)) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ
        padInit f) +
      (((diagInv ht * projFirst M) ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ padInit f) +
      (((diagInv ht * projFirst M) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ padInit g) := rfl

/-- Compact penalized-time fully discrete forward wave formulation. -/
@[expose, nolint defsWithUnderscore]
def IsFullyDiscretePenalizedSol {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (f g : Fin N → ℝ) (Sbar U : Fin M × Fin N → ℝ) : Prop :=
  (((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) +
  ((penalizedTimeOp ht Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U) -
  (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) =
    fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g + Sbar

theorem isFullyDiscretePenalizedSol_def {M N : ℕ} (ht : Fin M → ℝ) (wx c σ : Fin N → ℝ)
    (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (f g : Fin N → ℝ) (Sbar U : Fin M × Fin N → ℝ) :
    IsFullyDiscretePenalizedSol ht wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar U =
      ((((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ
          (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ U) +
        ((penalizedTimeOp ht Dtj ⊗ₖ (diagSq σ + semiDiscreteB wx c αL βL αR βR)) *ᵥ U) -
        (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ (diagSq c * semiDiscreteDxx wx Dmx)) *ᵥ U) =
          fullyDiscreteTildeSAT ht wx c σ Dti αL βL αR βR f g + Sbar) := rfl

/-- Equivalence between the second-order fully discrete forward formulation with
$\mu_1 = \mu_2 = \mu_3 = \mu_4 = -1$ and the penalized-time formulation. -/
theorem fullyDiscreteForward_iff_penalized {M N : ℕ} (ht : Fin M → ℝ) (_hht : ∀ k, ht k ≠ 0)
    (wx c σ : Fin N → ℝ) (Dti Dtj : Matrix (Fin M) (Fin M) ℝ) (Dmx : Matrix (Fin N) (Fin N) ℝ)
    (αL βL αR βR : ℝ) (_hαL : αL ≠ 0) (_hαR : αR ≠ 0) (f g : Fin N → ℝ)
    (Sbar U : Fin M × Fin N → ℝ) :
    IsFullyDiscreteForwardSol ht wx c σ Dti Dtj Dmx αL βL αR βR (-1) (-1) (-1) (-1) f g Sbar U ↔
      IsFullyDiscretePenalizedSol ht wx c σ Dti Dtj Dmx αL βL αR βR f g Sbar U := by
  let P := diagInv ht * projFirst M
  let Idx : Matrix (Fin N) (Fin N) ℝ := 1
  let σB := diagSq σ + semiDiscreteB wx c αL βL αR βR
  have hprod : penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj =
      Dti * Dtj + Dti * P + P * Dtj + P * P := by
    rw [penalizedTimeOp_def, penalizedTimeOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
    abel
  have h1 : (((penalizedTimeOp ht Dti * penalizedTimeOp ht Dtj) ⊗ₖ Idx) *ᵥ U) =
      (((Dti * Dtj) ⊗ₖ Idx) *ᵥ U) + (((Dti * P) ⊗ₖ Idx) *ᵥ U) +
        (((P * Dtj) ⊗ₖ Idx) *ᵥ U) + (((P * P) ⊗ₖ Idx) *ᵥ U) := by
    rw [hprod, Matrix.add_kronecker, Matrix.add_kronecker, Matrix.add_kronecker,
      Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec]
  have h2 : (penalizedTimeOp ht Dtj ⊗ₖ σB) *ᵥ U =
      ((Dtj ⊗ₖ σB) *ᵥ U) + ((P ⊗ₖ σB) *ᵥ U) := by
    rw [penalizedTimeOp_def, Matrix.add_kronecker, Matrix.add_mulVec]
  have h3 : ((P * Dtj) ⊗ₖ Idx) *ᵥ U = (P ⊗ₖ Idx) *ᵥ ((Dtj ⊗ₖ Idx) *ᵥ U) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  have h4 : (((penalizedTimeOp ht Dti * P) ⊗ₖ Idx) *ᵥ padInit f) =
      (((Dti * P) ⊗ₖ Idx) *ᵥ padInit f) + (((P * P) ⊗ₖ Idx) *ᵥ padInit f) := by
    rw [penalizedTimeOp_def, Matrix.add_mul, Matrix.add_kronecker, Matrix.add_mulVec]
  rw [isFullyDiscreteForwardSol_def, isFullyDiscretePenalizedSol_def, fullyDiscreteSAT_def,
    fullyDiscreteTildeSAT_def, h1, h2, h3, h4]
  simp only [Matrix.mulVec_sub]
  constructor <;> intro h <;> ext ki <;> have hki := congrFun h ki <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hki ⊢ <;> linarith

/-- Non-vacuity witness: on the 2-node trapezoidal space-time DP-SBP grid ($M = N = 2$), the
non-constant space-time solution $\mathbf{U}_{0,i} = 0$, $\mathbf{U}_{1,i} = 1$ with initial
displacement $\mathbf{f} = \mathbf{0}$, initial velocity $\mathbf{g} = \mathbf{1}$, $\sigma = 0$,
$c = 1$, and homogeneous Neumann boundary conditions satisfies the time upwind condition, solves
both the penalized-time formulation and the forward formulation with $\mu_i = -1$, has auxiliary
velocity $\mathbf{V} = \mathbf{1}$, and attains strictly positive initial and final discrete
energies $\mathcal{E}_0 = \mathcal{E}_2 = 1/2 > 0$. -/
theorem fullyDiscreteForward_trapezoidal_witness :
    let f : Fin 2 → ℝ := 0
    let g : Fin 2 → ℝ := fun _ ↦ 1
    let U : Fin 2 × Fin 2 → ℝ := fun ki ↦ if ki.1.1 = 0 then 0 else 1
    let V := auxVelocity trapezoidalWeights trapezoidalDiff (-1) f U
    IsTimeUpwindOperator trapezoidalWeights trapezoidalDiff ∧
    IsFullyDiscretePenalizedSol trapezoidalWeights trapezoidalWeights (fun _ ↦ 1) (fun _ ↦ 0)
      trapezoidalDiff trapezoidalDiff trapezoidalDiff 1 0 1 0 f g 0 U ∧
    IsFullyDiscreteForwardSol trapezoidalWeights trapezoidalWeights (fun _ ↦ 1) (fun _ ↦ 0)
      trapezoidalDiff trapezoidalDiff trapezoidalDiff 1 0 1 0 (-1) (-1) (-1) (-1) f g 0 U ∧
    0 < fullyDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff f g U V 0 ∧
    0 < fullyDiscreteEnergy trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff f g U V 2 := by
  intro f g U V
  have hup := isTimeUpwindOperator_left_of_isDPSBP isDPSBPOperator_trapezoidal
  have hdt : trapezoidalDiff *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 := by
    ext i; rw [trapezoidalDiff_def]; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hV_eq : V = fun _ ↦ 1 := by
    ext ⟨k, i⟩
    dsimp only [V]
    rw [auxVelocity_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := congrFun (timeSlice_kronecker_mulVec trapezoidalDiff
      (1 : Matrix (Fin 2) (Fin 2) ℝ) U k) i
    have h2 := congrFun (timeSlice_kronecker_mulVec (diagInv trapezoidalWeights * projFirst 2)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) (U - padInit f) k) i
    rw [timeSlice_apply] at h1 h2; rw [h1, h2]
    simp only [Matrix.one_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      Fin.isValue, U, f, timeSlice_apply, padInit_zero, sub_zero, diagInv_def, projFirst_def,
      Matrix.diagonal_mul, trapezoidalWeights_def, Matrix.vecMulVec_apply, trapezoidalDiff_def,
      stdBasisFirst_apply]
    fin_cases k <;> fin_cases i <;> norm_num
  have hpen_U1 : ((penalizedTimeOp trapezoidalWeights trapezoidalDiff ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ U) = fun _ ↦ 1 := by
    ext ⟨k, i⟩
    have h1 := congrFun (timeSlice_kronecker_mulVec
      (penalizedTimeOp trapezoidalWeights trapezoidalDiff)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) U k) i
    rw [timeSlice_apply] at h1; rw [h1]
    simp only [penalizedTimeOp_def, Matrix.add_apply, Matrix.one_mulVec, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, U, timeSlice_apply, diagInv_def,
      projFirst_def, Matrix.diagonal_mul, trapezoidalWeights_def, Matrix.vecMulVec_apply,
      trapezoidalDiff_def, stdBasisFirst_apply]
    fin_cases k <;> fin_cases i <;> norm_num
  have hpen_sol : IsFullyDiscretePenalizedSol trapezoidalWeights trapezoidalWeights (fun _ ↦ 1)
      (fun _ ↦ 0) trapezoidalDiff trapezoidalDiff trapezoidalDiff 1 0 1 0 f g 0 U := by
    rw [isFullyDiscretePenalizedSol_def, fullyDiscreteTildeSAT_def]
    have hl1 : ((penalizedTimeOp trapezoidalWeights trapezoidalDiff *
        penalizedTimeOp trapezoidalWeights trapezoidalDiff) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ U =
        ((diagInv trapezoidalWeights * projFirst 2) ⊗ₖ
          (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ padInit g := by
      calc ((penalizedTimeOp trapezoidalWeights trapezoidalDiff *
              penalizedTimeOp trapezoidalWeights trapezoidalDiff) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ U
          = (penalizedTimeOp trapezoidalWeights trapezoidalDiff ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ
              ((penalizedTimeOp trapezoidalWeights trapezoidalDiff ⊗ₖ
                (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ U) := by
              rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
        _ = (penalizedTimeOp trapezoidalWeights trapezoidalDiff ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (fun _ ↦ 1) := by rw [hpen_U1]
        _ = ((diagInv trapezoidalWeights * projFirst 2) ⊗ₖ
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ padInit g := by
              ext ⟨k, i⟩
              have h1 := congrFun (timeSlice_kronecker_mulVec
                (penalizedTimeOp trapezoidalWeights trapezoidalDiff)
                (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ ↦ 1) k) i
              have h2 := congrFun (timeSlice_kronecker_mulVec
                (diagInv trapezoidalWeights * projFirst 2)
                (1 : Matrix (Fin 2) (Fin 2) ℝ) (padInit g) k) i
              rw [timeSlice_apply] at h1 h2; rw [h1, h2]
              simp only [penalizedTimeOp_def, Matrix.add_apply, Matrix.one_mulVec,
                Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue, g,
                timeSlice_apply, padInit_apply, stdBasisFirst_apply, diagInv_def, projFirst_def,
                Matrix.diagonal_mul, trapezoidalWeights_def, Matrix.vecMulVec_apply,
                trapezoidalDiff_def]
              fin_cases k <;> fin_cases i <;> norm_num
    have hσB0 : diagSq (fun _ : Fin 2 ↦ (0 : ℝ)) +
        semiDiscreteB trapezoidalWeights (fun _ ↦ 1) 1 0 1 0 = 0 := by
      ext i j; simp [diagSq_apply, semiDiscreteB_apply]
    have hDxx1 : (diagSq (fun _ : Fin 2 ↦ (1 : ℝ)) *
        semiDiscreteDxx trapezoidalWeights trapezoidalDiff) *ᵥ (fun _ ↦ 1) = 0 := by
      rw [← Matrix.mulVec_mulVec, semiDiscreteDxx_mulVec, hdt, Matrix.mulVec_zero,
        Matrix.mulVec_zero, Matrix.mulVec_zero, neg_zero, Matrix.mulVec_zero]
    have hl3 : (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
        (diagSq (fun _ ↦ 1) * semiDiscreteDxx trapezoidalWeights trapezoidalDiff)) *ᵥ U) = 0 := by
      ext ⟨k, i⟩
      have hk := congrFun (timeSlice_kronecker_mulVec (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (diagSq (fun _ ↦ 1) * semiDiscreteDxx trapezoidalWeights trapezoidalDiff) U k) i
      rw [timeSlice_apply] at hk; rw [hk]
      have hts : ∀ l : Fin 2,
          (diagSq (fun _ : Fin 2 ↦ (1 : ℝ)) *
            semiDiscreteDxx trapezoidalWeights trapezoidalDiff) *ᵥ timeSlice U l = 0 := fun l ↦ by
        fin_cases l <;> dsimp only
        · have h0 : timeSlice U ⟨0, by decide⟩ = 0 := rfl
          rw [h0, Matrix.mulVec_zero]
        · have h1 : timeSlice U ⟨1, by decide⟩ = fun _ ↦ 1 := rfl
          rw [h1, hDxx1]
      simp [hts]
    rw [hl1, hσB0, hl3, Matrix.kronecker_zero, Matrix.kronecker_zero, Matrix.zero_mulVec,
      Matrix.zero_mulVec, padInit_zero, Matrix.mulVec_zero, add_zero, sub_zero, zero_add,
      zero_add, add_zero]
  have htrap_ne : ∀ k : Fin 2, trapezoidalWeights k ≠ 0 := fun k ↦ by
    fin_cases k <;> simp [trapezoidalWeights_def]
  refine ⟨hup, hpen_sol, (fullyDiscreteForward_iff_penalized trapezoidalWeights htrap_ne
    trapezoidalWeights (fun _ ↦ 1) (fun _ ↦ 0) trapezoidalDiff trapezoidalDiff trapezoidalDiff
    1 0 1 0 one_ne_zero one_ne_zero f g 0 U).mpr hpen_sol, ?_, ?_⟩
  · rw [fullyDiscreteEnergy_zero, Matrix.mulVec_zero, weightedNormSq_def, weightedInner_def,
      weightedNormSq_def, weightedInner_def, trapezoidalWeights_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, g,
      diagInv_mulVec, inv_one, one_mul, Pi.zero_apply, mul_zero, add_zero]
    norm_num
  · rw [fullyDiscreteEnergy_of_pos trapezoidalWeights (fun _ ↦ 1) trapezoidalDiff f g U V
      (by omega) (by omega)]
    have hV1 : timeSlice V ⟨2 - 1, by omega⟩ = fun _ ↦ 1 := by
      ext i; simp [timeSlice_apply, hV_eq]
    have hU1 : timeSlice U ⟨2 - 1, by omega⟩ = fun _ ↦ 1 := rfl
    rw [hV1, hU1, hdt, weightedNormSq_def, weightedInner_def, weightedNormSq_def,
      weightedInner_def, trapezoidalWeights_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      diagInv_mulVec, inv_one, one_mul, Pi.zero_apply, mul_zero, add_zero]
    norm_num

end PenalizedTimeFormulation

end Papers.arxiv_2603_17014
