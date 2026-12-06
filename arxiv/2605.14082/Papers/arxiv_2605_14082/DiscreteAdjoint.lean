module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aashutosh Sharma, Andreas Bartel, Manuel
   Schaller, "Goal-Oriented Time Adaptivity for Linear Port-Hamiltonian Differential-Algebraic
   Equations of Index 1", arXiv:2605.14082, https://arxiv.org/abs/2605.14082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14082.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Discrete Adjoint Scheme, Stability, and Parallel Block-Jacobi Contraction

This module formalizes Section 3.2 (block primal/adjoint systems, Definition 3.6, Remark 3.7,
Lemma 3.8, and Erratum 3) and Section 5 (parallel Block-Jacobi adjoint approximation,
Proposition 5.1, and Remark 5.2) of Sharma, Bartel, and Schaller (`arXiv:2605.14082`).

## Main definitions
* `primalBlockOp`, `adjointBlockOp`: block lower- and upper-bidiagonal discrete operators
  (Eqs. (31)–(33)).
* `IsDiscreteAdjointSol`, `IsDiscreteAdjointSolZeroLast`: backward dG(0) adjoint scheme under the
  repaired Convention A (`z_k^N` solved from `R_{N-1}`, zero terminal ghost `z_k^{N+1} = 0`) and
  Convention B (`z_k^{N-1} = 0` from the proof of Lemma 3.8).
* `adjointDiscreteNormSq`, `adjointDiscreteNormSqFull`: discrete adjoint stability norms (Eq. (36)).
* `gammaMat`, `blockJacobiIter`: Block-Jacobi amplification matrix `Γ_i = (E₁₁ + k_i Sᵀ)⁻¹ E₁₁`
  and parallel Jacobi iterates (Eqs. (50)–(51)).
* `muMin`: generalized minimum Rayleigh quotient `α / λ_max(E₁₁)` for Remark 5.2.

## Main results
* `inner_primalBlockOp_eq_adjointBlockOp`: exact discrete transpose duality `⟨A x, z⟩ = ⟨x, Aᵀ z⟩`.
* `adjoint_scheme_literal_inconsistent`: Erratum 3 showing literal Definition 3.6 is inconsistent
  when `R_{N-1} ≠ 0`.
* `existsUnique_discreteAdjointSol`: unique solvability of the discrete adjoint scheme (Remark 3.7).
* `lemma_backward_scaled_to_unscaled`, `lemma_adjoint_stability`,
  `lemma_adjoint_stability_uniform_of_alpha_pos`: variable-step backward stability (Lemma 3.8).
* `prop_contraction`, `blockJacobiIter_exact_of_ge`, `remark_contraction_rate_eigenvalue`:
  strict `E₁₁`-contraction, finite-sweep convergence, and spectral radius bound (Section 5).
-/

namespace Papers.arxiv_2605_14082

open Matrix Filter
open scoped InnerProductSpace BigOperators Topology

public section

/-! ### Block Primal and Adjoint Systems (Eqs. (31)–(33)) -/

/-- Block lower-bidiagonal primal operator `(A x)_0 = (E₁₁ + k₀ S) x₀` and
`(A x)_{i+1} = (E₁₁ + k_{i+1} S) x_{i+1} - E₁₁ x_i` (Eq. (31), `eq:primal-block`). -/
noncomputable def primalBlockOp {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x : DiscreteSpace N r) : DiscreteSpace N r :=
  fun i =>
    matApply (red.E₁₁ + G.step i • red.S) (x i) -
      if 0 < i.val then matApply red.E₁₁ (x ⟨i.val - 1, by omega⟩) else 0

theorem primalBlockOp_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x : DiscreteSpace N r) :
    primalBlockOp red G x = fun i =>
      matApply (red.E₁₁ + G.step i • red.S) (x i) -
        if 0 < i.val then matApply red.E₁₁ (x ⟨i.val - 1, by omega⟩) else 0 := by
  rfl

@[simp]
theorem primalBlockOp_zero {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x : DiscreteSpace N r) (hN : 0 < N) :
    primalBlockOp red G x ⟨0, hN⟩ =
      matApply (red.E₁₁ + G.step ⟨0, hN⟩ • red.S) (x ⟨0, hN⟩) := by
  simp [primalBlockOp_def]

@[simp]
theorem primalBlockOp_succ {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x : DiscreteSpace N r) {i : ℕ} (hi : i + 1 < N) :
    primalBlockOp red G x ⟨i + 1, hi⟩ =
      matApply (red.E₁₁ + G.step ⟨i + 1, hi⟩ • red.S) (x ⟨i + 1, hi⟩) -
        matApply red.E₁₁ (x ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  simp [primalBlockOp_def]

/-- Block upper-bidiagonal adjoint operator `(Aᵀ z)_i = (E₁₁ + k_i Sᵀ) z_i - E₁₁ z_{i+1}`
for `i + 1 < N` and `(Aᵀ z)_{N-1} = (E₁₁ + k_{N-1} Sᵀ) z_{N-1}` (Eq. (33), `eq:adjoint-block`). -/
noncomputable def adjointBlockOp {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (z : DiscreteSpace N r) : DiscreteSpace N r :=
  fun i =>
    matApply (red.E₁₁ + G.step i • red.Sᵀ) (z i) -
      if h : i.val + 1 < N then matApply red.E₁₁ (z ⟨i.val + 1, h⟩) else 0

theorem adjointBlockOp_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (z : DiscreteSpace N r) :
    adjointBlockOp red G z = fun i =>
      matApply (red.E₁₁ + G.step i • red.Sᵀ) (z i) -
        if h : i.val + 1 < N then matApply red.E₁₁ (z ⟨i.val + 1, h⟩) else 0 := by
  rfl

@[simp]
theorem adjointBlockOp_lt {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (z : DiscreteSpace N r) {i : ℕ} (hi : i + 1 < N) :
    adjointBlockOp red G z ⟨i, Nat.lt_of_succ_lt hi⟩ =
      matApply (red.E₁₁ + G.step ⟨i, Nat.lt_of_succ_lt hi⟩ • red.Sᵀ)
        (z ⟨i, Nat.lt_of_succ_lt hi⟩) - matApply red.E₁₁ (z ⟨i + 1, hi⟩) := by
  simp [adjointBlockOp_def, hi]

@[simp]
theorem adjointBlockOp_last {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (z : DiscreteSpace N r) (hN : 0 < N) :
    adjointBlockOp red G z ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ =
      matApply (red.E₁₁ + G.step ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ • red.Sᵀ)
        (z ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) := by
  have hnot : ¬ ((N - 1) + 1 < N) := by omega
  simp [adjointBlockOp_def, hnot]

/-- Exact block transpose duality `⟨A x, z⟩ = ⟨x, Aᵀ z⟩` (Eqs. (31)–(33)). -/
theorem inner_primalBlockOp_eq_adjointBlockOp {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (x z : DiscreteSpace N r) :
    ∑ i : Fin N, ⟪primalBlockOp red G x i, z i⟫_ℝ =
      ∑ i : Fin N, ⟪x i, adjointBlockOp red G z i⟫_ℝ := by
  have hE : red.E₁₁ᵀ = red.E₁₁ := red.posDef_E₁₁.isHermitian.eq
  have hlhs : ∑ i : Fin N, ⟪primalBlockOp red G x i, z i⟫_ℝ =
      (∑ i : Fin N, ⟪matApply (red.E₁₁ + G.step i • red.S) (x i), z i⟫_ℝ) -
        ∑ i : Fin N, if 0 < i.val then
          ⟪matApply red.E₁₁ (x ⟨i.val - 1, by omega⟩), z i⟫_ℝ else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [primalBlockOp_def]; dsimp only; split_ifs <;> simp [inner_sub_left]
  have hrhs : ∑ i : Fin N, ⟪x i, adjointBlockOp red G z i⟫_ℝ =
      (∑ i : Fin N, ⟪x i, matApply (red.E₁₁ + G.step i • red.Sᵀ) (z i)⟫_ℝ) -
        ∑ i : Fin N, if h : i.val + 1 < N then
          ⟪x i, matApply red.E₁₁ (z ⟨i.val + 1, h⟩)⟫_ℝ else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [adjointBlockOp_def]; dsimp only; split_ifs <;> simp [inner_sub_right]
  rw [hlhs, hrhs]; congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_matApply_left, Matrix.transpose_add, Matrix.transpose_smul, hE]
  · cases N with
    | zero => simp
    | succ n =>
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add,
          Fin.val_last, ↓reduceDIte, add_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj : j.castSucc.val + 1 < n + 1 := by simp [j.isLt]
        simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.add_sub_cancel, hj, ↓reduceDIte]
        rw [inner_matApply_left, hE]; rfl

/-! ### Definition 3.6, Erratum 3, and Well-Posedness (Remark 3.7) -/

/-- Repaired Convention A discrete adjoint solution (`def:adjoint-scheme`, Eq. (33)/(35)):
`Aᵀ z_k = R`, i.e. solving `(E₁₁ + k_i Sᵀ) z_k^i = E₁₁ z_k^{i+1} + R_i` backward with
zero terminal ghost `z_k^N = 0` beyond index `N - 1`. -/
def IsDiscreteAdjointSol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) : Prop :=
  adjointBlockOp red G zk = R

theorem isDiscreteAdjointSol_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) :
    IsDiscreteAdjointSol red G R zk = (adjointBlockOp red G zk = R) := by rfl

/-- Convention B discrete adjoint solution from the proof of Lemma 3.8 (lines 1088–1093):
`z_k^{N-1} = 0` at the final interval and `(E₁₁ + k_i Sᵀ) z_k^i = E₁₁ z_k^{i+1} + R_i`
for `i + 1 < N`. -/
def IsDiscreteAdjointSolZeroLast {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (hN : 0 < N) (R zk : DiscreteSpace N r) : Prop :=
  zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
    ∀ (i : ℕ) (hi : i + 1 < N),
      matApply (red.E₁₁ + G.step ⟨i, Nat.lt_of_succ_lt hi⟩ • red.Sᵀ)
        (zk ⟨i, Nat.lt_of_succ_lt hi⟩) =
          matApply red.E₁₁ (zk ⟨i + 1, hi⟩) + R ⟨i, Nat.lt_of_succ_lt hi⟩

theorem isDiscreteAdjointSolZeroLast_def {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (hN : 0 < N) (R zk : DiscreteSpace N r) :
    IsDiscreteAdjointSolZeroLast red G hN R zk =
      (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0 ∧
        ∀ (i : ℕ) (hi : i + 1 < N),
          matApply (red.E₁₁ + G.step ⟨i, Nat.lt_of_succ_lt hi⟩ • red.Sᵀ)
            (zk ⟨i, Nat.lt_of_succ_lt hi⟩) =
              matApply red.E₁₁ (zk ⟨i + 1, hi⟩) + R ⟨i, Nat.lt_of_succ_lt hi⟩) := by rfl

/-- **Erratum 3 (Literal Definition 3.6 inconsistency)**:
Imposing both `z_k^{N-1} = 0` (the literal "Set `z_k^N := 0`" on the last 1-based interval)
and the final backward equation `(E₁₁ + k_{N-1} Sᵀ) z_k^{N-1} = E₁₁ 0 + R_{N-1}` contradicts
`R_{N-1} ≠ 0`. -/
theorem adjoint_scheme_literal_inconsistent {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (hN : 0 < N) (R zk : DiscreteSpace N r)
    (hzero : zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0)
    (heq : matApply (red.E₁₁ + G.step ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ • red.Sᵀ)
      (zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
        matApply red.E₁₁ (0 : StateVec r) + R ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)
    (hR : R ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ ≠ 0) : False := by
  rw [hzero, matApply_zero, matApply_zero, zero_add] at heq; exact hR heq.symm

private noncomputable def backAdjointAux {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) : ℕ → StateVec r
  | 0 => 0
  | d + 1 =>
      if h : N - (d + 1) < N then
        matApply (red.E₁₁ + G.step ⟨N - (d + 1), h⟩ • red.Sᵀ)⁻¹
          (R ⟨N - (d + 1), h⟩ + matApply red.E₁₁ (backAdjointAux red G R d))
      else 0

private theorem matApply_inv_step_cancel {r : ℕ} (red : ReducedPHSystem r) {k : ℝ}
    (hk : 0 ≤ k) (v : StateVec r) :
    matApply (red.E₁₁ + k • red.Sᵀ) (matApply (red.E₁₁ + k • red.Sᵀ)⁻¹ v) = v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_adjointStepMatrix hk)
  rw [← matApply_mul, Matrix.mul_nonsing_inv _ hdet, matApply_one]

private theorem matApply_inv_step_left {r : ℕ} (red : ReducedPHSystem r) {k : ℝ}
    (hk : 0 ≤ k) (v : StateVec r) :
    matApply (red.E₁₁ + k • red.Sᵀ)⁻¹ (matApply (red.E₁₁ + k • red.Sᵀ) v) = v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_adjointStepMatrix hk)
  rw [← matApply_mul, Matrix.nonsing_inv_mul _ hdet, matApply_one]

private theorem backAdjoint_isSol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) :
    IsDiscreteAdjointSol red G R (fun i : Fin N => backAdjointAux red G R (N - i.val)) := by
  rw [isDiscreteAdjointSol_def]; funext i
  have hd : N - i.val = (N - (i.val + 1)) + 1 := by omega
  have hidx : N - ((N - (i.val + 1)) + 1) = i.val := by omega
  have hlt : N - ((N - (i.val + 1)) + 1) < N := by omega
  have hval : backAdjointAux red G R (N - i.val) =
      matApply (red.E₁₁ + G.step i • red.Sᵀ)⁻¹
        (R i + matApply red.E₁₁ (backAdjointAux red G R (N - (i.val + 1)))) := by
    rw [hd]; simp only [backAdjointAux, hlt, ↓reduceDIte]
    rw [show (⟨N - ((N - (i.val + 1)) + 1), hlt⟩ : Fin N) = i from Fin.ext hidx]
  simp only [adjointBlockOp_def]
  by_cases hi : i.val + 1 < N
  · rw [dite_eq_left_iff.mpr (fun h => (h hi).elim), hval,
      matApply_inv_step_cancel red (G.step_nonneg i), add_sub_cancel_right]
  · have hzero : N - (i.val + 1) = 0 := by omega
    rw [dite_eq_right_iff.mpr (fun h => (hi h).elim), hval, hzero, backAdjointAux,
      matApply_zero, add_zero, matApply_inv_step_cancel red (G.step_nonneg i), sub_zero]

/-- **Remark 3.7 (Well-posedness of the discrete adjoint scheme)**:
for every `R : DiscreteSpace N r`, `adjointBlockOp red G zk = R` has a unique solution. -/
theorem existsUnique_discreteAdjointSol {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) :
    ∃! zk : DiscreteSpace N r, IsDiscreteAdjointSol red G R zk := by
  let zk : DiscreteSpace N r := fun i => backAdjointAux red G R (N - i.val)
  refine ⟨zk, backAdjoint_isSol red G R, fun w hw => ?_⟩
  change IsDiscreteAdjointSol red G R w at hw
  rw [isDiscreteAdjointSol_def] at hw
  have hzk : adjointBlockOp red G zk = R := backAdjoint_isSol red G R
  have hstep : ∀ d : ℕ, ∀ i : Fin N, N - i.val ≤ d → w i = zk i := by
    intro d; induction d with
    | zero => intro i hi; omega
    | succ d ih =>
        intro i hi
        by_cases hle : N - i.val ≤ d
        · exact ih i hle
        · have heq : adjointBlockOp red G w i = adjointBlockOp red G zk i := by
            rw [congrFun hw i, congrFun hzk i]
          simp only [adjointBlockOp_def] at heq
          have hmul : matApply (red.E₁₁ + G.step i • red.Sᵀ) (w i) =
              matApply (red.E₁₁ + G.step i • red.Sᵀ) (zk i) := by
            by_cases hip : i.val + 1 < N
            · simp only [hip, ↓reduceDIte] at heq
              rw [ih ⟨i.val + 1, hip⟩ (by dsimp only; omega)] at heq
              exact sub_left_inj.mp heq
            · simpa only [hip, ↓reduceDIte, sub_zero] using heq
          have hinv := congrArg (matApply (red.E₁₁ + G.step i • red.Sᵀ)⁻¹) hmul
          rwa [matApply_inv_step_left red (G.step_nonneg i),
            matApply_inv_step_left red (G.step_nonneg i)] at hinv
  exact funext fun i => hstep N i (by omega)

private theorem isDiscreteAdjointSolZeroLast_iff {r N : ℕ} {T : ℝ}
    (red : ReducedPHSystem r) (G : TimeGrid N T) (hN : 0 < N) (R zk : DiscreteSpace N r) :
    IsDiscreteAdjointSolZeroLast red G hN R zk ↔
      IsDiscreteAdjointSol red G (fun i => if i.val + 1 < N then R i else 0) zk := by
  rw [isDiscreteAdjointSolZeroLast_def, isDiscreteAdjointSol_def]
  constructor
  · rintro ⟨hlast, hrec⟩; funext i
    by_cases hi : i.val + 1 < N
    · have hii : (⟨i.val, Nat.lt_of_succ_lt hi⟩ : Fin N) = i := by ext; rfl
      have h1 := hrec i.val hi
      rw [hii] at h1
      rw [← hii, adjointBlockOp_lt red G zk hi, hii, h1, add_sub_cancel_left]
      simp only [hi, ↓reduceIte]
    · have hidx : i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by ext; dsimp only; omega
      conv_lhs => rw [hidx]
      rw [adjointBlockOp_last red G zk hN, hlast, matApply_zero]
      simp only [hi, ↓reduceIte]
  · intro hsol; refine ⟨?_, fun i hi => ?_⟩
    · have h1 := congrFun hsol ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
      have hnot : ¬ ((N - 1) + 1 < N) := by omega
      rw [adjointBlockOp_last red G zk hN] at h1
      simp only [hnot, ↓reduceIte] at h1
      have hinv := congrArg (matApply (red.E₁₁ + G.step ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ •
        red.Sᵀ)⁻¹) h1
      rwa [matApply_inv_step_left red (G.step_nonneg _), matApply_zero] at hinv
    · have h1 := congrFun hsol ⟨i, Nat.lt_of_succ_lt hi⟩
      rw [adjointBlockOp_lt red G zk hi] at h1
      simp only [hi, ↓reduceIte] at h1
      exact (eq_add_of_sub_eq h1).trans (add_comm _ _)

/-- **Well-posedness of Convention B discrete adjoint scheme**:
for every `R : DiscreteSpace N r` and `0 < N`, `IsDiscreteAdjointSolZeroLast` has a unique
solution. -/
theorem existsUnique_discreteAdjointSolZeroLast {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (hN : 0 < N) (R : DiscreteSpace N r) :
    ∃! zk : DiscreteSpace N r, IsDiscreteAdjointSolZeroLast red G hN R zk := by
  simp_rw [isDiscreteAdjointSolZeroLast_iff]
  exact existsUnique_discreteAdjointSol red G _

/-! ### Adjoint Step Amplification Matrix `Γ(k)` (Eq. (51)) -/

/-- Block-Jacobi / backward-step amplification matrix `Γ(k) = (E₁₁ + k Sᵀ)⁻¹ E₁₁`
(Eq. (51), `eq:Gamma-def`). -/
noncomputable def gammaMat {r : ℕ} (red : ReducedPHSystem r) (k : ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  (red.E₁₁ + k • red.Sᵀ)⁻¹ * red.E₁₁

theorem gammaMat_def {r : ℕ} (red : ReducedPHSystem r) (k : ℝ) :
    gammaMat red k = (red.E₁₁ + k • red.Sᵀ)⁻¹ * red.E₁₁ := by rfl

theorem energyNormSq_gammaMat_identity {r : ℕ} (red : ReducedPHSystem r) {k : ℝ} (hk : 0 ≤ k)
    (v : StateVec r) :
    energyNormSq red.E₁₁ v =
      energyNormSq red.E₁₁ (matApply (gammaMat red k) v) +
        2 * k * ⟪matApply (symPart red.S) (matApply (gammaMat red k) v),
          matApply (gammaMat red k) v⟫_ℝ +
        energyNormSq red.E₁₁ (v - matApply (gammaMat red k) v) := by
  set w := matApply (gammaMat red k) v
  have hstep : matApply (red.E₁₁ + k • red.Sᵀ) w = matApply red.E₁₁ v := by
    dsimp only [w]; rw [gammaMat_def, ← matApply_mul, ← Matrix.mul_assoc]
    have hdet : IsUnit (red.E₁₁ + k • red.Sᵀ).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_adjointStepMatrix hk)
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hdiff : matApply red.E₁₁ (v - w) = k • matApply red.Sᵀ w := by
    rw [matApply_sub, ← hstep, matApply_add_matrix, matApply_smul_matrix]; abel
  have hv_split : v = w + (v - w) := by abel
  conv_lhs => rw [hv_split]
  rw [energyNormSq_add red.posDef_E₁₁.isHermitian w (v - w), hdiff, inner_smul_left]
  simp only [conj_trivial]; rw [inner_matApply_transpose_self, inner_matApply_symPart]; ring

theorem energyNormSq_gammaMat_le {r : ℕ} (red : ReducedPHSystem r) {k : ℝ} (hk : 0 ≤ k)
    (v : StateVec r) :
    energyNormSq red.E₁₁ (matApply (gammaMat red k) v) ≤ energyNormSq red.E₁₁ v := by
  have hid := energyNormSq_gammaMat_identity red hk v
  have h1 : 0 ≤ ⟪matApply (symPart red.S) (matApply (gammaMat red k) v),
      matApply (gammaMat red k) v⟫_ℝ := by
    rw [inner_matApply_symPart]; exact red.inner_S_nonneg _
  have h2 : 0 ≤ energyNormSq red.E₁₁ (v - matApply (gammaMat red k) v) :=
    energyNormSq_nonneg red.posDef_E₁₁.posSemidef _
  have h3 : 0 ≤ 2 * k * ⟪matApply (symPart red.S) (matApply (gammaMat red k) v),
      matApply (gammaMat red k) v⟫_ℝ :=
    mul_nonneg (mul_nonneg (by norm_num) hk) h1
  linarith

theorem energyNorm_gammaMat_le {r : ℕ} (red : ReducedPHSystem r) {k : ℝ} (hk : 0 ≤ k)
    (v : StateVec r) :
    energyNorm red.E₁₁ (matApply (gammaMat red k) v) ≤ energyNorm red.E₁₁ v := by
  rw [energyNorm_def, energyNorm_def]
  exact Real.sqrt_le_sqrt (energyNormSq_gammaMat_le red hk v)

/-! ### Lemma 3.8: Discrete Adjoint Stability (Eq. (36)) -/

/-- Discrete adjoint stability squared norm (LHS of Eq. (36), `eq:adjoint-discrete-stability`):
`‖z_k^0‖² + ∑_{i=0}^{N-2} ‖z_k^{i+1} - z_k^i‖² + ∑_{i=0}^{N-2} k_i ‖z_k^i‖²`. -/
noncomputable def adjointDiscreteNormSq {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) : ℝ :=
  ‖zk ⟨0, hN⟩‖ ^ 2 +
    (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) +
    ∑ i : Fin (N - 1), G.step ⟨i.val, by omega⟩ * ‖zk ⟨i.val, by omega⟩‖ ^ 2

theorem adjointDiscreteNormSq_def {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) :
    adjointDiscreteNormSq G hN zk =
      ‖zk ⟨0, hN⟩‖ ^ 2 +
        (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) +
        ∑ i : Fin (N - 1), G.step ⟨i.val, by omega⟩ * ‖zk ⟨i.val, by omega⟩‖ ^ 2 := by rfl

/-- Full-sum discrete adjoint stability squared norm including the final `k_{N-1} ‖z_k^{N-1}‖²`
term, which dominates `adjointDiscreteNormSq`. -/
noncomputable def adjointDiscreteNormSqFull {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) : ℝ :=
  ‖zk ⟨0, hN⟩‖ ^ 2 +
    (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) +
    ∑ i : Fin N, G.step i * ‖zk i‖ ^ 2

theorem adjointDiscreteNormSqFull_def {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) :
    adjointDiscreteNormSqFull G hN zk =
      ‖zk ⟨0, hN⟩‖ ^ 2 +
        (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) +
        ∑ i : Fin N, G.step i * ‖zk i‖ ^ 2 := by rfl

theorem adjointDiscreteNormSq_nonneg {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) : 0 ≤ adjointDiscreteNormSq G hN zk := by
  rw [adjointDiscreteNormSq_def]
  refine add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (G.step_nonneg _) (sq_nonneg _))

theorem adjointDiscreteNormSqFull_nonneg {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) : 0 ≤ adjointDiscreteNormSqFull G hN zk := by
  rw [adjointDiscreteNormSqFull_def]
  refine add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (G.step_nonneg _) (sq_nonneg _))

theorem adjointDiscreteNormSq_le_full {N r : ℕ} {T : ℝ} (G : TimeGrid N T) (hN : 0 < N)
    (zk : DiscreteSpace N r) :
    adjointDiscreteNormSq G hN zk ≤ adjointDiscreteNormSqFull G hN zk := by
  rw [adjointDiscreteNormSq_def, adjointDiscreteNormSqFull_def]
  refine add_le_add le_rfl ?_
  cases N with
  | zero => omega
  | succ n =>
      rw [Fin.sum_univ_castSucc]
      have hsub : (∑ i : Fin (n + 1 - 1),
          G.step ⟨i.val, by omega⟩ * ‖zk ⟨i.val, by omega⟩‖ ^ 2) =
          ∑ i : Fin n, G.step i.castSucc * ‖zk i.castSucc‖ ^ 2 := rfl
      rw [hsub]
      exact le_add_of_nonneg_right (mul_nonneg (G.step_nonneg _) (sq_nonneg _))

theorem adjointDiscreteNormSqFull_eq_of_zeroLast {N r : ℕ} {T : ℝ} (G : TimeGrid N T)
    (hN : 0 < N) {zk : DiscreteSpace N r} (hlast : zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) :
    adjointDiscreteNormSqFull G hN zk = adjointDiscreteNormSq G hN zk := by
  rw [adjointDiscreteNormSqFull_def, adjointDiscreteNormSq_def]
  congr 1
  cases N with
  | zero => omega
  | succ n =>
      rw [Fin.sum_univ_castSucc, show zk (Fin.last n) = 0 by convert hlast using 2; ext; simp]
      rw [norm_zero, sq, mul_zero, mul_zero, add_zero]; rfl

/-- Shifted reduced system `S_μ = S + μ E₁₁` for `μ ≥ 0` (Remark 2.2, `rem:scaling`). -/
noncomputable def shiftedReduced {r : ℕ} (red : ReducedPHSystem r) (μ : ℝ) (hμ : 0 ≤ μ) :
    ReducedPHSystem r where
  E₁₁ := red.E₁₁
  S := red.S + μ • red.E₁₁
  posDef_E₁₁ := red.posDef_E₁₁
  posSemidef_symS := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsym : symPart (red.S + μ • red.E₁₁) = symPart red.S + μ • red.E₁₁ := by
      ext i j
      have hE : red.E₁₁ j i = red.E₁₁ i j := by
        simpa using congrFun (congrFun red.posDef_E₁₁.isHermitian.eq i) j
      simp only [symPart_def, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul]
      rw [hE]; ring
    refine ⟨symPart_isHermitian _, fun v => ?_⟩
    rw [hsym, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    exact add_nonneg (red.posSemidef_symS.dotProduct_mulVec_nonneg v)
      (mul_nonneg hμ (red.posDef_E₁₁.posSemidef.dotProduct_mulVec_nonneg v))

@[simp]
theorem shiftedReduced_E₁₁ {r : ℕ} (red : ReducedPHSystem r) (μ : ℝ) (hμ : 0 ≤ μ) :
    (shiftedReduced red μ hμ).E₁₁ = red.E₁₁ := by rfl

@[simp]
theorem shiftedReduced_S {r : ℕ} (red : ReducedPHSystem r) (μ : ℝ) (hμ : 0 ≤ μ) :
    (shiftedReduced red μ hμ).S = red.S + μ • red.E₁₁ := by rfl

private theorem sum_fin_eq_range {M : ℕ} (g : Fin M → ℝ) :
    ∑ j : Fin M, g j = ∑ i ∈ Finset.range M, if h : i < M then g ⟨i, h⟩ else 0 := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < M then g ⟨i, h⟩ else 0)]
  exact Finset.sum_congr rfl fun j _ => by simp [j.isLt]

private theorem energyNormSq_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ)
    (v : StateVec r) : energyNormSq A (c • v) = c ^ 2 * energyNormSq A v := by
  rw [energyNormSq_def, energyNormSq_def, matApply_smul, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]; ring

private theorem energyNorm_smul {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (c : ℝ) (v : StateVec r) :
    energyNorm A (c • v) = |c| * energyNorm A v := by
  rw [energyNorm_def, energyNorm_def, energyNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs]

private theorem inner_energyNorm_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (u v : StateVec r) :
    ⟪matApply A u, v⟫_ℝ ≤ energyNorm A u * energyNorm A v := by
  by_cases hb : ⟪matApply A u, v⟫_ℝ ≤ 0
  · exact hb.trans (mul_nonneg (energyNorm_nonneg A u) (energyNorm_nonneg A v))
  · have hb_pos : 0 < ⟪matApply A u, v⟫_ℝ := lt_of_not_ge hb
    set a := energyNormSq A u; set b := ⟪matApply A u, v⟫_ℝ; set c := energyNormSq A v
    have ha : 0 ≤ a := energyNormSq_nonneg hA u
    have hc : 0 ≤ c := energyNormSq_nonneg hA v
    have hAt : Aᵀ = A := hA.isHermitian.eq
    have hq : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t => by
      have h0 := energyNormSq_nonneg hA (u + t • v)
      rw [energyNormSq_add hA.isHermitian, matApply_smul, inner_smul_left, energyNormSq_smul,
        show ⟪matApply A v, u⟫_ℝ = b by rw [inner_matApply_left, hAt, real_inner_comm]] at h0
      simp only [conj_trivial] at h0; linarith only [h0]
    have hc_pos : 0 < c := by
      by_contra hc0
      have hbad := hq (-(a + 1) / (2 * b))
      rw [le_antisymm (not_lt.mp hc0) hc, mul_zero, add_zero,
        show 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) by field_simp [hb_pos.ne']] at hbad
      linarith only [hbad]
    have hmin := hq (-b / c)
    rw [add_assoc, show 2 * (-b / c) * b + (-b / c) ^ 2 * c = -(b ^ 2 / c) by
      field_simp [hc_pos.ne']; ring] at hmin
    have hsq : b ^ 2 ≤ a * c := (div_le_iff₀ hc_pos).mp (by linarith only [hmin])
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq hb_pos.le, Real.sqrt_mul ha] at hsqrt
    simpa only [energyNorm_def] using hsqrt

private theorem energyNorm_add_le {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : A.PosSemidef) (u v : StateVec r) :
    energyNorm A (u + v) ≤ energyNorm A u + energyNorm A v := by
  have hcs := inner_energyNorm_le hA v u
  have hexp := energyNormSq_add hA.isHermitian u v
  rw [← energyNorm_sq hA u, ← energyNorm_sq hA v] at hexp
  have hsq : energyNormSq A (u + v) ≤ (energyNorm A u + energyNorm A v) ^ 2 := by
    have hr : (energyNorm A u) ^ 2 + 2 * (energyNorm A v * energyNorm A u) +
        (energyNorm A v) ^ 2 = (energyNorm A u + energyNorm A v) ^ 2 := by ring
    linarith only [hcs, hexp, hr]
  rw [energyNorm_def]
  simpa [Real.sqrt_sq (add_nonneg (energyNorm_nonneg A u) (energyNorm_nonneg A v))] using
    Real.sqrt_le_sqrt hsq

private theorem norm_add_sq_le_paramYoung {r : ℕ} (u v : StateVec r) {ε : ℝ} (hε : 0 < ε) :
    ‖u + v‖ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 + (1 + ε⁻¹) * ‖v‖ ^ 2 := by
  have hsq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_add_sq_real u v
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hq : 0 ≤ ε * (‖u‖ - ε⁻¹ * ‖v‖) ^ 2 := mul_nonneg hε.le (sq_nonneg _)
  have hexp : ε * (‖u‖ - ε⁻¹ * ‖v‖) ^ 2 = ε * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + ε⁻¹ * ‖v‖ ^ 2 := by
    field_simp [hε.ne']; ring
  linarith only [hsq, hcs, hq, hexp]

private theorem lambdaMinE_mul_norm_le_matApply {r : ℕ} (red : ReducedPHSystem r)
    (v : StateVec r) : red.lambdaMinE * ‖v‖ ≤ ‖matApply red.E₁₁ v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have h1 : red.lambdaMinE * ‖v‖ * ‖v‖ ≤ energyNormSq red.E₁₁ v := by
      simpa [sq, mul_assoc] using red.lambdaMinE_mul_norm_sq_le v
    have h2 : energyNormSq red.E₁₁ v ≤ ‖matApply red.E₁₁ v‖ * ‖v‖ := by
      rw [energyNormSq_def]; exact real_inner_le_norm _ _
    exact le_of_mul_le_mul_right (h1.trans h2) (norm_pos_iff.mpr hv)

private theorem matApply_norm_le {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) (v : StateVec r) :
    ‖matApply M v‖ ≤ ‖M.toEuclideanLin.toContinuousLinearMap‖ * ‖v‖ := by
  rw [matApply_def]; exact M.toEuclideanLin.toContinuousLinearMap.le_opNorm v

private theorem matApply_shifted_sub {r : ℕ} (red : ReducedPHSystem r) (k μ : ℝ)
    (v : StateVec r) :
    matApply (red.E₁₁ + k • red.Sᵀ) v =
      matApply (red.E₁₁ + k • (red.S + μ • red.E₁₁)ᵀ) v - (k * μ) • matApply red.E₁₁ v := by
  have hE : red.E₁₁ᵀ = red.E₁₁ := red.posDef_E₁₁.isHermitian.eq
  simp only [Matrix.transpose_add, Matrix.transpose_smul, hE, smul_add, matApply_add_matrix,
    matApply_smul_matrix, smul_smul]; abel

private theorem backward_err_pointwise {r N : ℕ} {T : ℝ} (hr : 0 < r)
    (red : ReducedPHSystem r) (hT : 0 ≤ T) (G : TimeGrid N T)
    {μ : ℝ} (hμ : 0 ≤ μ) (zmu : DiscreteSpace N r) (eAt : ℕ → StateVec r)
    (he_zero : eAt N = 0)
    (hstep : ∀ (i : ℕ) (hi : i < N),
      matApply (red.E₁₁ + G.step ⟨i, hi⟩ • red.Sᵀ) (eAt i) =
        matApply red.E₁₁ (eAt (i + 1)) +
          (G.step ⟨i, hi⟩ * μ) • matApply red.E₁₁ (zmu ⟨i, hi⟩)) :
    ∀ i : Fin N, ‖eAt i.val‖ ^ 2 ≤
      (red.lambdaMaxE / red.lambdaMinE) * T * μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 := by
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  let term : ℕ → ℝ := fun j =>
    if h : j < N then G.step ⟨j, h⟩ * energyNorm red.E₁₁ (zmu ⟨j, h⟩) else 0
  have h_e_rec : ∀ (i : ℕ) (hi : i < N), energyNorm red.E₁₁ (eAt i) ≤
      energyNorm red.E₁₁ (eAt (i + 1)) + μ * term i := fun i hi => by
    have hs := congrArg (matApply (red.E₁₁ + G.step ⟨i, hi⟩ • red.Sᵀ)⁻¹) (hstep i hi)
    rw [matApply_inv_step_left red (G.step_nonneg _), matApply_add, matApply_smul,
      ← matApply_mul, ← matApply_mul, ← gammaMat_def] at hs
    rw [hs]
    refine (energyNorm_add_le red.posDef_E₁₁.posSemidef _ _).trans (add_le_add
      (energyNorm_gammaMat_le red (G.step_nonneg _) _) ?_)
    rw [energyNorm_smul, abs_of_nonneg (mul_nonneg (G.step_nonneg _) hμ),
      mul_comm (G.step ⟨i, hi⟩) μ, mul_assoc]
    simp only [term, hi, ↓reduceDIte]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (energyNorm_gammaMat_le red (G.step_nonneg _) _) (G.step_nonneg _)) hμ
  have h_e_tail : ∀ (d i : ℕ), i ≤ N → N - i ≤ d →
      energyNorm red.E₁₁ (eAt i) ≤ μ * ∑ j ∈ Finset.Ico i N, term j := by
    intro d; induction d with
    | zero => intro i _ hd; rw [show i = N by omega, he_zero, energyNorm_zero]; simp
    | succ d ih =>
        intro i hiN hd
        by_cases heqN : i = N
        · rw [heqN, he_zero, energyNorm_zero]; simp
        · have hi_lt : i < N := lt_of_le_of_ne hiN heqN
          rw [(Finset.insert_Ico_succ_left_eq_Ico hi_lt).symm, Finset.sum_insert (by simp)]
          have h1 := add_le_add (ih (i + 1) hi_lt (by omega)) (le_refl (μ * term i))
          exact ((h_e_rec i hi_lt).trans h1).trans_eq
            (by rw [mul_add, Order.succ_eq_add_one, add_comm])
  have h_cs : (∑ j : Fin N, G.step j * energyNorm red.E₁₁ (zmu j)) ^ 2 ≤
      T * (red.lambdaMaxE * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun j => Real.sqrt (G.step j))
      (fun j => Real.sqrt (G.step j) * energyNorm red.E₁₁ (zmu j))
    rw [Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (G.step_nonneg j)],
      (Finset.sum_congr rfl fun j _ => Real.sq_sqrt (G.step_nonneg j)).trans G.sum_steps] at hcs
    have h3 : (∑ j : Fin N, (Real.sqrt (G.step j) * energyNorm red.E₁₁ (zmu j)) ^ 2) ≤
        red.lambdaMaxE * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (G.step_nonneg j), energyNorm_sq red.posDef_E₁₁.posSemidef]
      exact (mul_le_mul_of_nonneg_left (red.energyNormSq_le_lambdaMaxE (zmu j))
        (G.step_nonneg j)).trans_eq (by ring)
    exact hcs.trans (mul_le_mul_of_nonneg_left h3 hT)
  intro i
  have hle_sum : ∑ j ∈ Finset.Ico i.val N, term j ≤
      ∑ j : Fin N, G.step j * energyNorm red.E₁₁ (zmu j) := by
    have hsub : ∑ j ∈ Finset.Ico i.val N, term j ≤ ∑ j ∈ Finset.range N, term j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun (_ : ℕ) hx => Finset.mem_range.mpr (Finset.mem_Ico.mp hx).2)
        (fun x _ _ => by
          dsimp only [term]; split_ifs
          · exact mul_nonneg (G.step_nonneg _) (energyNorm_nonneg _ _)
          · exact le_rfl)
    rw [sum_fin_eq_range]
    exact hsub.trans_eq (Finset.sum_congr rfl fun j hj => by simp [term, Finset.mem_range.mp hj])
  have hle_mu := (h_e_tail N i.val i.isLt.le (Nat.sub_le N i.val)).trans
    (mul_le_mul_of_nonneg_left hle_sum hμ)
  have hsq_e : energyNormSq red.E₁₁ (eAt i.val) ≤
      μ ^ 2 * (T * (red.lambdaMaxE * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2)) := by
    rw [← energyNorm_sq red.posDef_E₁₁.posSemidef (eAt i.val)]
    exact (pow_le_pow_left₀ (energyNorm_nonneg _ _) hle_mu 2).trans
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left h_cs (sq_nonneg μ))
  have hnorm_le : ‖eAt i.val‖ ^ 2 ≤
      (μ ^ 2 * (T * (red.lambdaMaxE * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2))) /
        red.lambdaMinE :=
    (le_div_iff₀ hmin_pos).mpr
      (by rw [mul_comm]; exact (red.lambdaMinE_mul_norm_sq_le _).trans hsq_e)
  exact hnorm_le.trans_eq (by ring)

private theorem backward_err_jump {r N : ℕ} {T : ℝ} (hr : 0 < r)
    (red : ReducedPHSystem r) (hT : 0 ≤ T) (G : TimeGrid N T)
    {μ : ℝ} (hμ : 0 ≤ μ) (zmu : DiscreteSpace N r) (eAt : ℕ → StateVec r)
    (hstep : ∀ (i : ℕ) (hi : i < N),
      matApply (red.E₁₁ + G.step ⟨i, hi⟩ • red.Sᵀ) (eAt i) =
        matApply red.E₁₁ (eAt (i + 1)) +
          (G.step ⟨i, hi⟩ * μ) • matApply red.E₁₁ (zmu ⟨i, hi⟩))
    (hpt : ∀ i : Fin N, ‖eAt i.val‖ ^ 2 ≤
      (red.lambdaMaxE / red.lambdaMinE) * T * μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2) :
    let C_E := ‖red.E₁₁.toEuclideanLin.toContinuousLinearMap‖
    let C_S := ‖red.Sᵀ.toEuclideanLin.toContinuousLinearMap‖
    let κ := red.lambdaMaxE / red.lambdaMinE
    ∑ i : Fin (N - 1), ‖eAt (i.val + 1) - eAt i.val‖ ^ 2 ≤
      ((2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) / red.lambdaMinE ^ 2) *
        μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 := by
  intro C_E C_S κ
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  have hmax_pos : 0 < red.lambdaMaxE := red.lambdaMaxE_pos hr
  let B : Fin N → ℝ := fun j =>
    (2 * G.step j ^ 2 * μ ^ 2 * C_E ^ 2 * ‖zmu j‖ ^ 2 +
      2 * G.step j ^ 2 * C_S ^ 2 * ‖eAt j.val‖ ^ 2) / red.lambdaMinE ^ 2
  have hterm : ∀ j : Fin N, ‖eAt (j.val + 1) - eAt j.val‖ ^ 2 ≤ B j := fun j => by
    set kj := G.step j
    have hdiff_eq : matApply red.E₁₁ (eAt j.val - eAt (j.val + 1)) =
        kj • (μ • matApply red.E₁₁ (zmu j) - matApply red.Sᵀ (eAt j.val)) := by
      have hs := hstep j.val j.isLt
      simp only [Fin.eta] at hs
      rw [matApply_add_matrix, matApply_smul_matrix] at hs
      rw [matApply_sub, smul_sub, smul_smul, show kj = G.step j from rfl]
      exact sub_eq_of_eq_add' (by rw [eq_sub_of_add_eq hs]; abel)
    have hnorm_E : red.lambdaMinE * ‖eAt (j.val + 1) - eAt j.val‖ ≤
        kj * (μ * C_E * ‖zmu j‖ + C_S * ‖eAt j.val‖) := by
      calc red.lambdaMinE * ‖eAt (j.val + 1) - eAt j.val‖
          = red.lambdaMinE * ‖eAt j.val - eAt (j.val + 1)‖ := by rw [norm_sub_rev]
        _ ≤ ‖matApply red.E₁₁ (eAt j.val - eAt (j.val + 1))‖ :=
            lambdaMinE_mul_norm_le_matApply red _
        _ ≤ kj * (μ * C_E * ‖zmu j‖ + C_S * ‖eAt j.val‖) := by
            rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (G.step_nonneg _)]
            refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (G.step_nonneg _)
            rw [norm_smul, Real.norm_of_nonneg hμ, mul_assoc]
            exact add_le_add (mul_le_mul_of_nonneg_left (matApply_norm_le red.E₁₁ _) hμ)
              (matApply_norm_le red.Sᵀ _)
    have hsq1 := pow_le_pow_left₀ (mul_nonneg hmin_pos.le (norm_nonneg _)) hnorm_E 2
    have h2 := mul_le_mul_of_nonneg_left
      (add_sq_le (a := μ * C_E * ‖zmu j‖) (b := C_S * ‖eAt j.val‖)) (sq_nonneg kj)
    rw [mul_pow] at hsq1
    rw [show (kj * (μ * C_E * ‖zmu j‖ + C_S * ‖eAt j.val‖)) ^ 2 =
      kj ^ 2 * (μ * C_E * ‖zmu j‖ + C_S * ‖eAt j.val‖) ^ 2 by ring] at hsq1
    exact (le_div_iff₀ (sq_pos_of_pos hmin_pos)).mpr
      (by rw [mul_comm]; exact (hsq1.trans h2).trans_eq (by ring))
  have hsum_lift : ∑ i : Fin (N - 1), ‖eAt (i.val + 1) - eAt i.val‖ ^ 2 ≤ ∑ j : Fin N, B j := by
    cases N with
    | zero => simp
    | succ n =>
        rw [Fin.sum_univ_castSucc]
        exact (Finset.sum_le_sum fun i _ => hterm i.castSucc).trans (le_add_of_nonneg_right
          (div_nonneg (add_nonneg (by positivity) (by positivity)) (sq_nonneg _)))
  have hkj2 : ∀ j : Fin N, G.step j ^ 2 ≤ T * G.step j := fun j => by
    have hle : G.step j ≤ T := by
      simpa [G.sum_steps] using
        Finset.single_le_sum (fun x _ => G.step_nonneg x) (Finset.mem_univ j)
    rw [sq]; exact mul_le_mul_of_nonneg_right hle (G.step_nonneg j)
  have ht1 : ∑ j : Fin N, 2 * G.step j ^ 2 * μ ^ 2 * C_E ^ 2 * ‖zmu j‖ ^ 2 ≤
      2 * T * C_E ^ 2 * μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
    rw [show 2 * G.step j ^ 2 * μ ^ 2 * C_E ^ 2 * ‖zmu j‖ ^ 2 =
      G.step j ^ 2 * (2 * μ ^ 2 * C_E ^ 2 * ‖zmu j‖ ^ 2) by ring]
    exact (mul_le_mul_of_nonneg_right (hkj2 j) (by positivity)).trans_eq (by ring)
  have hsum_k2 : ∑ j : Fin N, G.step j ^ 2 ≤ T ^ 2 :=
    (Finset.sum_le_sum fun j _ => hkj2 j).trans_eq (by rw [← Finset.mul_sum, G.sum_steps, sq])
  have ht2 : ∑ j : Fin N, 2 * G.step j ^ 2 * C_S ^ 2 * ‖eAt j.val‖ ^ 2 ≤
      2 * C_S ^ 2 * T ^ 3 * κ * μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 := by
    have hS_nn : 0 ≤ ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (G.step_nonneg j) (sq_nonneg _)
    have hκ_nn : 0 ≤ κ := div_nonneg hmax_pos.le hmin_pos.le
    have h1 : ∑ j : Fin N, 2 * G.step j ^ 2 * C_S ^ 2 * ‖eAt j.val‖ ^ 2 ≤
        ∑ j : Fin N, G.step j ^ 2 *
          (2 * C_S ^ 2 * (κ * T * μ ^ 2 * ∑ l : Fin N, G.step l * ‖zmu l‖ ^ 2)) :=
      Finset.sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hpt j)
          (by positivity : 0 ≤ 2 * G.step j ^ 2 * C_S ^ 2)).trans_eq (by ring)
    rw [← Finset.sum_mul] at h1
    exact (h1.trans (mul_le_mul_of_nonneg_right hsum_k2 (by positivity))).trans_eq (by ring)
  have hnum : (∑ j : Fin N, 2 * G.step j ^ 2 * μ ^ 2 * C_E ^ 2 * ‖zmu j‖ ^ 2 +
      ∑ j : Fin N, 2 * G.step j ^ 2 * C_S ^ 2 * ‖eAt j.val‖ ^ 2) / red.lambdaMinE ^ 2 ≤
      ((2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) / red.lambdaMinE ^ 2) *
        μ ^ 2 * ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2 :=
    (div_le_div_of_nonneg_right (add_le_add ht1 ht2) (sq_nonneg _)).trans_eq (by ring)
  refine hsum_lift.trans ?_
  simpa only [B, ← Finset.sum_div, Finset.sum_add_distrib] using hnum

private theorem backward_scaled_assembly {r N : ℕ} {T : ℝ} (hr : 0 < r)
    (red : ReducedPHSystem r) (hT : 0 ≤ T) (hN : 0 < N) (G : TimeGrid N T)
    {μ : ℝ} (hμ : 0 < μ) (zk zmu : DiscreteSpace N r) (eAt : ℕ → StateVec r)
    (he_eq : ∀ i : Fin N, eAt i.val = zk i - zmu i) (he_zero : eAt N = 0)
    (hstep : ∀ (i : ℕ) (hi : i < N),
      matApply (red.E₁₁ + G.step ⟨i, hi⟩ • red.Sᵀ) (eAt i) =
        matApply red.E₁₁ (eAt (i + 1)) +
          (G.step ⟨i, hi⟩ * μ) • matApply red.E₁₁ (zmu ⟨i, hi⟩)) :
    let C_E := ‖red.E₁₁.toEuclideanLin.toContinuousLinearMap‖
    let C_S := ‖red.Sᵀ.toEuclideanLin.toContinuousLinearMap‖
    let κ := red.lambdaMaxE / red.lambdaMinE
    let A := κ * T + (2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) / red.lambdaMinE ^ 2 + κ * T ^ 2
    adjointDiscreteNormSqFull G hN zk ≤
      (1 + μ + (μ + μ ^ 2) * A) * adjointDiscreteNormSqFull G hN zmu := by
  intro C_E C_S κ A
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  have hmax_pos : 0 < red.lambdaMaxE := red.lambdaMaxE_pos hr
  have h1m_nn : 0 ≤ 1 + μ⁻¹ := add_nonneg zero_le_one (inv_nonneg.mpr hμ.le)
  have hpt := backward_err_pointwise hr red hT G hμ.le zmu eAt he_zero hstep
  have hbj_e := backward_err_jump hr red hT G hμ.le zmu eAt hstep hpt
  set S_zmu := ∑ j : Fin N, G.step j * ‖zmu j‖ ^ 2
  set NJ := ∑ i : Fin (N - 1), ‖zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩‖ ^ 2
  have hbw_e : ∑ i : Fin N, G.step i * ‖eAt i.val‖ ^ 2 ≤ κ * T ^ 2 * μ ^ 2 * S_zmu := by
    have h1 : ∑ i : Fin N, G.step i * ‖eAt i.val‖ ^ 2 ≤
        ∑ i : Fin N, G.step i * (κ * T * μ ^ 2 * S_zmu) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hpt i) (G.step_nonneg i)
    rw [← Finset.sum_mul, G.sum_steps] at h1; exact h1.trans_eq (by ring)
  have hb0 : ‖zk ⟨0, hN⟩‖ ^ 2 ≤ (1 + μ) * ‖zmu ⟨0, hN⟩‖ ^ 2 +
      (1 + μ⁻¹) * (κ * T * μ ^ 2 * S_zmu) := by
    rw [show zk ⟨0, hN⟩ = zmu ⟨0, hN⟩ + eAt 0 by rw [he_eq ⟨0, hN⟩]; abel]
    exact (norm_add_sq_le_paramYoung (zmu ⟨0, hN⟩) (eAt 0) hμ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpt ⟨0, hN⟩) h1m_nn))
  have hbw : (∑ i : Fin N, G.step i * ‖zk i‖ ^ 2) ≤
      (1 + μ) * S_zmu + (1 + μ⁻¹) * (κ * T ^ 2 * μ ^ 2 * S_zmu) := by
    have h1 : (∑ i : Fin N, G.step i * ‖zk i‖ ^ 2) ≤
        ∑ i : Fin N, ((1 + μ) * (G.step i * ‖zmu i‖ ^ 2) +
          (1 + μ⁻¹) * (G.step i * ‖eAt i.val‖ ^ 2)) := Finset.sum_le_sum fun i _ => by
      rw [show zk i = zmu i + eAt i.val by rw [he_eq i]; abel]
      exact (mul_le_mul_of_nonneg_left (norm_add_sq_le_paramYoung (zmu i) (eAt i.val) hμ)
        (G.step_nonneg i)).trans_eq (by ring)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbw_e h1m_nn))
  have hbj : (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) ≤
      (1 + μ) * NJ + (1 + μ⁻¹) * (((2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) /
        red.lambdaMinE ^ 2) * μ ^ 2 * S_zmu) := by
    have h1 : (∑ i : Fin (N - 1), ‖zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩‖ ^ 2) ≤
        ∑ i : Fin (N - 1), ((1 + μ) *
          ‖zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩‖ ^ 2 +
          (1 + μ⁻¹) * ‖eAt (i.val + 1) - eAt i.val‖ ^ 2) := Finset.sum_le_sum fun i _ => by
      rw [show zk ⟨i.val + 1, by omega⟩ - zk ⟨i.val, by omega⟩ =
        (zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩) +
          (eAt (i.val + 1) - eAt i.val) by
        rw [he_eq ⟨i.val + 1, by omega⟩, he_eq ⟨i.val, by omega⟩]; abel]
      exact norm_add_sq_le_paramYoung _ _ hμ
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    exact h1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hbj_e h1m_nn))
  have hmul_mu : (1 + μ⁻¹) * μ ^ 2 = μ + μ ^ 2 := by field_simp [hμ.ne']; ring
  have hA_nn : 0 ≤ A := by dsimp only [A, κ]; positivity
  have hS_le : S_zmu ≤ adjointDiscreteNormSqFull G hN zmu := by
    rw [adjointDiscreteNormSqFull_def]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hsum_all := add_le_add (add_le_add hb0 hbj) hbw
  rw [← adjointDiscreteNormSqFull_def] at hsum_all
  have hrew : ((1 + μ) * ‖zmu ⟨0, hN⟩‖ ^ 2 + (1 + μ⁻¹) * (κ * T * μ ^ 2 * S_zmu)) +
      ((1 + μ) * NJ + (1 + μ⁻¹) * (((2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) /
        red.lambdaMinE ^ 2) * μ ^ 2 * S_zmu)) +
      ((1 + μ) * S_zmu + (1 + μ⁻¹) * (κ * T ^ 2 * μ ^ 2 * S_zmu)) =
      (1 + μ) * adjointDiscreteNormSqFull G hN zmu + (μ + μ ^ 2) * A * S_zmu := by
    rw [adjointDiscreteNormSqFull_def, ← hmul_mu]; dsimp only [NJ, S_zmu, A]; ring
  rw [hrew] at hsum_all
  exact hsum_all.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hS_le
    (mul_nonneg (add_nonneg hμ.le (sq_nonneg μ)) hA_nn))).trans_eq (by ring))

/-- **Backward scaled-to-unscaled estimate** (analog of Lemma 3.2 for variable time steps
and the transposed operator `Sᵀ` under Convention A). -/
theorem lemma_backward_scaled_to_unscaled {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 1 ≤ c μ) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk zmu : DiscreteSpace N r)
        {μ : ℝ} (hμ : 0 ≤ μ),
        IsDiscreteAdjointSol red G R zk →
        IsDiscreteAdjointSol (shiftedReduced red μ hμ) G R zmu →
        adjointDiscreteNormSqFull G hN zk ≤ c μ * adjointDiscreteNormSqFull G hN zmu := by
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  have hmax_pos : 0 < red.lambdaMaxE := red.lambdaMaxE_pos hr
  let C_E := ‖red.E₁₁.toEuclideanLin.toContinuousLinearMap‖
  let C_S := ‖red.Sᵀ.toEuclideanLin.toContinuousLinearMap‖
  let κ := red.lambdaMaxE / red.lambdaMinE
  let A := κ * T + (2 * T * C_E ^ 2 + 2 * C_S ^ 2 * T ^ 3 * κ) / red.lambdaMinE ^ 2 + κ * T ^ 2
  let c : ℝ → ℝ := fun μ => 1 + μ + (μ + μ ^ 2) * A
  have hA_nn : 0 ≤ A := by dsimp only [A, κ]; positivity
  have hc0 : c 0 = 1 := by simp [c]
  have hc_tend : Tendsto c (𝓝[≥] 0) (𝓝 1) := by
    have hcont : Continuous c := (continuous_const.add continuous_id).add
      ((continuous_id.add (continuous_id.pow 2)).mul continuous_const)
    exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hc0])
  have hc_ge : ∀ μ, 0 ≤ μ → 1 ≤ c μ := fun μ hμ => by
    dsimp only [c]
    linarith only [add_nonneg hμ (mul_nonneg (add_nonneg hμ (sq_nonneg μ)) hA_nn)]
  refine ⟨c, hc_tend, hc0, hc_ge, fun {N} hN G R zk zmu μ hμ hzk hzmu => ?_⟩
  by_cases hμ0 : μ = 0
  · subst hμ0
    have hzmu0 : IsDiscreteAdjointSol red G R zmu := by
      simpa [isDiscreteAdjointSol_def, adjointBlockOp_def] using hzmu
    rw [hc0, one_mul, (existsUnique_discreteAdjointSol red G R).unique hzk hzmu0]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ (Ne.symm hμ0)
    let eAt : ℕ → StateVec r := fun i => if h : i < N then zk ⟨i, h⟩ - zmu ⟨i, h⟩ else 0
    have hstep : ∀ (i : ℕ) (hi : i < N),
        matApply (red.E₁₁ + G.step ⟨i, hi⟩ • red.Sᵀ) (eAt i) =
          matApply red.E₁₁ (eAt (i + 1)) +
            (G.step ⟨i, hi⟩ * μ) • matApply red.E₁₁ (zmu ⟨i, hi⟩) := fun i hi => by
      let ii : Fin N := ⟨i, hi⟩
      rw [isDiscreteAdjointSol_def] at hzk hzmu
      have hk := congrFun hzk ii; have hm := congrFun hzmu ii
      simp only [adjointBlockOp_def, shiftedReduced_E₁₁, shiftedReduced_S] at hk hm
      simp only [eAt, hi, ↓reduceDIte]
      rw [matApply_sub, matApply_shifted_sub red (G.step ii) μ (zmu ii)]
      by_cases hip : i + 1 < N
      · have hcond : ii.val + 1 < N := hip
        simp only [hcond, hip, ↓reduceDIte] at hk hm ⊢
        rw [matApply_sub, eq_add_of_sub_eq hk, eq_add_of_sub_eq hm]; abel
      · have hcond : ¬ (ii.val + 1 < N) := hip
        simp only [hcond, hip, ↓reduceDIte, sub_zero, matApply_zero, zero_add] at hk hm ⊢
        rw [hk, hm]; abel
    exact backward_scaled_assembly hr red hT hN G hμ_pos zk zmu eAt
      (fun i => by simp [eAt, i.isLt]) (by simp [eAt]) hstep

/-- Backward scaled-to-unscaled estimate for Convention B (`IsDiscreteAdjointSolZeroLast`). -/
theorem lemma_backward_scaled_to_unscaled_zeroLast {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 1 ≤ c μ) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk zmu : DiscreteSpace N r)
        {μ : ℝ} (hμ : 0 ≤ μ),
        IsDiscreteAdjointSolZeroLast red G hN R zk →
        IsDiscreteAdjointSolZeroLast (shiftedReduced red μ hμ) G hN R zmu →
        adjointDiscreteNormSq G hN zk ≤ c μ * adjointDiscreteNormSq G hN zmu := by
  obtain ⟨c, hc_tend, hc0, hc_ge, hsc⟩ := lemma_backward_scaled_to_unscaled hr red hT
  refine ⟨c, hc_tend, hc0, hc_ge, ?_⟩
  intro N hN G R zk zmu μ hμ hzk hzmu
  let R' : DiscreteSpace N r := fun i => if i.val + 1 < N then R i else 0
  have hfull := hsc hN G R' zk zmu hμ
    ((isDiscreteAdjointSolZeroLast_iff red G hN R zk).mp hzk)
    ((isDiscreteAdjointSolZeroLast_iff (shiftedReduced red μ hμ) G hN R zmu).mp hzmu)
  rwa [adjointDiscreteNormSqFull_eq_of_zeroLast G hN hzk.1,
    adjointDiscreteNormSqFull_eq_of_zeroLast G hN hzmu.1] at hfull

private theorem shifted_stability_convA {r N : ℕ} {T : ℝ} (hr : 0 < r)
    (red : ReducedPHSystem r) (hN : 0 < N) (G : TimeGrid N T) (R zmu : DiscreteSpace N r)
    {μ : ℝ} (hμ : 0 ≤ μ) (hγ : 0 < red.alpha + μ * red.lambdaMinE)
    (hzmu : IsDiscreteAdjointSol (shiftedReduced red μ hμ) G R zmu) :
    let γ := red.alpha + μ * red.lambdaMinE
    adjointDiscreteNormSqFull G hN zmu ≤
      (1 / min (γ / 2) red.lambdaMinE) * (1 / γ) * ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  intro γ
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  let zAt : ℕ → StateVec r := fun i => if h : i < N then zmu ⟨i, h⟩ else 0
  have hstep : ∀ i : Fin N,
      matApply (red.E₁₁ + G.step i • (red.S + μ • red.E₁₁)ᵀ) (zmu i) =
        matApply red.E₁₁ (zAt (i.val + 1)) + R i := fun i => by
    rw [isDiscreteAdjointSol_def] at hzmu
    have h1 := congrFun hzmu i
    simp only [adjointBlockOp_def, shiftedReduced_E₁₁, shiftedReduced_S] at h1
    by_cases hip : i.val + 1 < N
    · simp only [zAt, hip, ↓reduceDIte] at h1 ⊢
      exact (sub_eq_iff_eq_add.mp h1).trans (add_comm _ _)
    · simp only [zAt, hip, ↓reduceDIte, sub_zero, matApply_zero, zero_add] at h1 ⊢; exact h1
  have hstep_ineq : ∀ i : Fin N,
      (energyNormSq red.E₁₁ (zmu i) - energyNormSq red.E₁₁ (zAt (i.val + 1))) +
        energyNormSq red.E₁₁ (zmu i - zAt (i.val + 1)) + γ * (G.step i * ‖zmu i‖ ^ 2) ≤
        (1 / γ) * (‖R i‖ ^ 2 / G.step i) := fun i => by
    set ki := G.step i
    have hki_pos : 0 < ki := G.step_pos i
    have hs := hstep i
    rw [matApply_add_matrix, matApply_smul_matrix] at hs
    have htest : ⟪matApply red.E₁₁ (zmu i - zAt (i.val + 1)), zmu i⟫_ℝ +
        ki * ⟪matApply (red.S + μ • red.E₁₁)ᵀ (zmu i), zmu i⟫_ℝ = ⟪R i, zmu i⟫_ℝ := by
      have h1 : matApply red.E₁₁ (zmu i - zAt (i.val + 1)) +
          ki • matApply (red.S + μ • red.E₁₁)ᵀ (zmu i) = R i := by
        rw [matApply_sub, sub_add_eq_add_sub, hs, add_sub_cancel_left]
      have h2 := congrArg (inner ℝ · (zmu i)) h1
      rwa [inner_add_left, inner_smul_left, conj_trivial] at h2
    have htele := inner_sub_self_eq_energyNormSq red.posDef_E₁₁.isHermitian
      (zmu i) (zAt (i.val + 1))
    have hcoerc : γ * ‖zmu i‖ ^ 2 ≤ ⟪matApply (red.S + μ • red.E₁₁)ᵀ (zmu i), zmu i⟫_ℝ := by
      rw [inner_matApply_transpose_self]; exact red.shifted_coercivity hμ (zmu i)
    have hyoung : ⟪R i, zmu i⟫_ℝ ≤
        (1 / (2 * γ)) * (‖R i‖ ^ 2 / ki) + (γ / 2) * ki * ‖zmu i‖ ^ 2 := by
      have hgk : 0 < γ * ki := mul_pos hγ hki_pos
      set s := Real.sqrt (γ * ki)
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hgk
      have hexp : (‖R i‖ / s - s * ‖zmu i‖) ^ 2 =
          ‖R i‖ ^ 2 / (γ * ki) - 2 * ‖R i‖ * ‖zmu i‖ + γ * ki * ‖zmu i‖ ^ 2 := by
        rw [sub_sq, div_pow, mul_pow, show s ^ 2 = γ * ki from Real.sq_sqrt hgk.le]
        field_simp [hs_pos.ne', hγ.ne', hki_pos.ne']
      linarith only [real_inner_le_norm (R i) (zmu i), sq_nonneg (‖R i‖ / s - s * ‖zmu i‖), hexp,
        show (1 / (2 * γ)) * (‖R i‖ ^ 2 / ki) = (1 / 2) * (‖R i‖ ^ 2 / (γ * ki)) by
          field_simp [hγ.ne', hki_pos.ne']]
    have hk_coerc := mul_le_mul_of_nonneg_left hcoerc hki_pos.le
    linarith only [htest, htele, hk_coerc, hyoung,
      show ki * (γ * ‖zmu i‖ ^ 2) = γ * (ki * ‖zmu i‖ ^ 2) by ring,
      show (γ / 2) * ki * ‖zmu i‖ ^ 2 = (1 / 2) * (γ * (ki * ‖zmu i‖ ^ 2)) by ring,
      show (1 / γ) * (‖R i‖ ^ 2 / ki) = 2 * ((1 / (2 * γ)) * (‖R i‖ ^ 2 / ki)) by
        field_simp [hγ.ne', hki_pos.ne']]
  have hsum :
      (∑ i : Fin N, (energyNormSq red.E₁₁ (zmu i) - energyNormSq red.E₁₁ (zAt (i.val + 1)))) +
        (∑ i : Fin N, energyNormSq red.E₁₁ (zmu i - zAt (i.val + 1))) +
        γ * (∑ i : Fin N, G.step i * ‖zmu i‖ ^ 2) ≤
      (1 / γ) * ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ => hstep_ineq i
    rwa [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have htele_sum :
      ∑ i : Fin N, (energyNormSq red.E₁₁ (zmu i) - energyNormSq red.E₁₁ (zAt (i.val + 1))) =
        energyNormSq red.E₁₁ (zmu ⟨0, hN⟩) := by
    have h1 : (∑ i : Fin N, (energyNormSq red.E₁₁ (zmu i) -
        energyNormSq red.E₁₁ (zAt (i.val + 1)))) = ∑ i ∈ Finset.range N,
        (energyNormSq red.E₁₁ (zAt i) - energyNormSq red.E₁₁ (zAt (i + 1))) := by
      rw [sum_fin_eq_range]
      exact Finset.sum_congr rfl fun i hi => by simp [zAt, Finset.mem_range.mp hi]
    have h2 := Finset.sum_range_sub' (fun i => energyNormSq red.E₁₁ (zAt i)) N
    rw [show zAt N = 0 by simp [zAt], energyNormSq_zero, sub_zero,
      show zAt 0 = zmu ⟨0, hN⟩ by simp [zAt, hN]] at h2
    exact h1.trans h2
  have hjmp_le : red.lambdaMinE *
      ∑ i : Fin (N - 1), ‖zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩‖ ^ 2 ≤
      ∑ i : Fin N, energyNormSq red.E₁₁ (zmu i - zAt (i.val + 1)) := by
    cases N with
    | zero => omega
    | succ n =>
        have h1 : red.lambdaMinE *
            ∑ i : Fin n, ‖zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩‖ ^ 2 ≤
            ∑ i : Fin n, energyNormSq red.E₁₁ (zmu i.castSucc - zAt (i.castSucc.val + 1)) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
          have hhi : i.castSucc.val + 1 < n + 1 := by simp [i.isLt]
          simp only [zAt, hhi, ↓reduceDIte]
          rw [show (⟨i.val, by omega⟩ : Fin (n + 1)) = i.castSucc from rfl,
            show (⟨i.val + 1, by omega⟩ : Fin (n + 1)) = ⟨i.castSucc.val + 1, hhi⟩ from rfl,
            norm_sub_rev]
          exact red.lambdaMinE_mul_norm_sq_le _
        rw [Fin.sum_univ_castSucc]
        exact h1.trans (le_add_of_nonneg_right (energyNormSq_nonneg red.posDef_E₁₁.posSemidef _))
  have hmin_le1 : min (γ / 2) red.lambdaMinE ≤ red.lambdaMinE := min_le_right _ _
  have hmin_le2 : min (γ / 2) red.lambdaMinE ≤ γ := (min_le_left _ _).trans (by linarith only [hγ])
  have hmin_pos_c : 0 < min (γ / 2) red.lambdaMinE := lt_min (by linarith only [hγ]) hmin_pos
  set N0 := ‖zmu ⟨0, hN⟩‖ ^ 2
  set NJ := ∑ i : Fin (N - 1), ‖zmu ⟨i.val + 1, by omega⟩ - zmu ⟨i.val, by omega⟩‖ ^ 2
  set NS := ∑ i : Fin N, G.step i * ‖zmu i‖ ^ 2
  have hlhs_le : min (γ / 2) red.lambdaMinE * adjointDiscreteNormSqFull G hN zmu ≤
      (1 / γ) * ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
    rw [adjointDiscreteNormSqFull_def]
    calc min (γ / 2) red.lambdaMinE * (N0 + NJ + NS)
        = min (γ / 2) red.lambdaMinE * N0 + min (γ / 2) red.lambdaMinE * NJ +
            min (γ / 2) red.lambdaMinE * NS := by ring
      _ ≤ red.lambdaMinE * N0 + red.lambdaMinE * NJ + γ * NS :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hmin_le1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hmin_le1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)))
            (mul_le_mul_of_nonneg_right hmin_le2
              (Finset.sum_nonneg fun i _ => mul_nonneg (G.step_nonneg i) (sq_nonneg _)))
      _ ≤ energyNormSq red.E₁₁ (zmu ⟨0, hN⟩) +
            (∑ i : Fin N, energyNormSq red.E₁₁ (zmu i - zAt (i.val + 1))) + γ * NS :=
          add_le_add (add_le_add (red.lambdaMinE_mul_norm_sq_le _) hjmp_le) le_rfl
      _ ≤ (1 / γ) * ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by rw [← htele_sum]; exact hsum
  rw [mul_assoc, one_div (min (γ / 2) red.lambdaMinE), one_div γ]
  rw [one_div γ] at hlhs_le
  exact (le_inv_mul_iff₀ hmin_pos_c).mpr hlhs_le

/-- Uniform-in-`T` discrete adjoint stability when `α > 0` (`μ = 0, c = 1`, Lemma 3.8). -/
theorem lemma_adjoint_stability_uniform_of_alpha_pos {r N : ℕ} (hr : 0 < r) (hN : 0 < N)
    {T : ℝ} (red : ReducedPHSystem r) (halpha : 0 < red.alpha)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) (hzk : IsDiscreteAdjointSol red G R zk) :
    adjointDiscreteNormSq G hN zk ≤
      (1 / min (red.alpha / 2) red.lambdaMinE) * (1 / red.alpha) *
        ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  have hzmu : IsDiscreteAdjointSol (shiftedReduced red 0 le_rfl) G R zk := by
    simpa [isDiscreteAdjointSol_def, adjointBlockOp_def] using hzk
  have hfull := shifted_stability_convA hr red hN G R zk le_rfl (by simpa using halpha) hzmu
  simpa using (adjointDiscreteNormSq_le_full G hN zk).trans hfull

private theorem stability_from_unif {r : ℕ} {T : ℝ} (hr : 0 < r) (red : ReducedPHSystem r)
    (P : ∀ {N : ℕ}, 0 < N → TimeGrid N T → DiscreteSpace N r → DiscreteSpace N r → Prop)
    (h_alpha_pos : 0 < red.alpha → ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T)
      (R zk : DiscreteSpace N r), P hN G R zk →
        adjointDiscreteNormSq G hN zk ≤
          (1 / min (red.alpha / 2) red.lambdaMinE) * (1 / red.alpha) *
            ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i)
    (h_unif : ∃ C_unif > 0, ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T)
      (R zk : DiscreteSpace N r), P hN G R zk →
        adjointDiscreteNormSq G hN zk ≤ C_unif * ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 0 ≤ c μ) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk : DiscreteSpace N r),
        P hN G R zk → ∀ {μ : ℝ}, 0 ≤ μ → 0 < red.alpha + μ →
          adjointDiscreteNormSq G hN zk ≤
            (1 / min ((red.alpha + μ) / 2) red.lambdaMinE) * (c μ / (red.alpha + μ)) *
              ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  by_cases halpha : 0 < red.alpha
  · let c : ℝ → ℝ := fun μ => (min ((red.alpha + μ) / 2) red.lambdaMinE * (red.alpha + μ)) /
      (min (red.alpha / 2) red.lambdaMinE * red.alpha)
    have hden_pos : 0 < min (red.alpha / 2) red.lambdaMinE * red.alpha :=
      mul_pos (lt_min (by linarith only [halpha]) hmin_pos) halpha
    have hc0 : c 0 = 1 := by dsimp only [c]; rw [add_zero, div_self hden_pos.ne']
    have hc_tend : Tendsto c (𝓝[≥] 0) (𝓝 1) := by
      have hcont : Continuous c :=
        ((((continuous_const.add continuous_id).div_const 2).min continuous_const).mul
          (continuous_const.add continuous_id)).div_const _
      exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hc0])
    refine ⟨c, hc_tend, hc0, fun μ hμ => div_nonneg (mul_nonneg
      (le_min (by linarith only [halpha, hμ]) hmin_pos.le) (by linarith only [halpha, hμ]))
      hden_pos.le, fun {N} hN G R zk hzk μ _ hpos => ?_⟩
    have hmin_mu_pos : 0 < min ((red.alpha + μ) / 2) red.lambdaMinE :=
      lt_min (by linarith only [hpos]) hmin_pos
    have heq : (1 / min ((red.alpha + μ) / 2) red.lambdaMinE) * (c μ / (red.alpha + μ)) =
        (1 / min (red.alpha / 2) red.lambdaMinE) * (1 / red.alpha) := by
      dsimp only [c]; field_simp [hmin_mu_pos.ne', hpos.ne', hden_pos.ne']
    rw [heq]; exact h_alpha_pos halpha hN G R zk hzk
  · have halpha0 : red.alpha = 0 := le_antisymm (not_lt.mp halpha) red.alpha_nonneg
    obtain ⟨C_unif, hC_pos, hunif_bound⟩ := h_unif
    set δ : ℝ := min (2 * red.lambdaMinE) (Real.sqrt (2 / C_unif))
    have hδ_pos : 0 < δ :=
      lt_min (by linarith only [hmin_pos]) (Real.sqrt_pos.mpr (div_pos (by norm_num) hC_pos))
    let c : ℝ → ℝ := fun μ =>
      if μ ≤ δ then 1 else max 1 (C_unif * min ((red.alpha + μ) / 2) red.lambdaMinE *
        (red.alpha + μ))
    have hc0 : c 0 = 1 := by simp [c, hδ_pos.le]
    have hc_tend : Tendsto c (𝓝[≥] 0) (𝓝 1) := by
      have hev : c =ᶠ[𝓝[≥] 0] fun _ => (1 : ℝ) := by
        filter_upwards [Ico_mem_nhdsGE hδ_pos] with μ hμ_mem; simp [c, hμ_mem.2.le]
      exact tendsto_const_nhds.congr' hev.symm
    refine ⟨c, hc_tend, hc0, fun μ _ => by
        dsimp only [c]
        split_ifs <;> [exact zero_le_one; exact le_trans zero_le_one (le_max_left _ _)],
      fun {N} hN G R zk hzk μ hμ hpos => ?_⟩
    rw [halpha0, zero_add] at hpos ⊢
    have hR_nn : 0 ≤ ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i :=
      Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (G.step_nonneg i)
    have hcoeff : C_unif ≤ (1 / min (μ / 2) red.lambdaMinE) * (c μ / μ) := by
      have hmin_mu : 0 < min (μ / 2) red.lambdaMinE := lt_min (by linarith only [hpos]) hmin_pos
      by_cases hle : μ ≤ δ
      · have h1 : μ / 2 ≤ red.lambdaMinE := by
          have := hle.trans (min_le_left _ _); linarith only [this]
        have h3 : μ ^ 2 ≤ 2 / C_unif := by
          have := pow_le_pow_left₀ hμ (hle.trans (min_le_right _ _)) 2
          rwa [Real.sq_sqrt (div_pos (by norm_num) hC_pos).le] at this
        have h4 : C_unif ≤ 2 / μ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hpos)).mpr
          (by rw [mul_comm]; exact (le_div_iff₀ hC_pos).mp h3)
        rw [show c μ = 1 by simp [c, hle], min_eq_left h1]
        exact h4.trans_eq (by field_simp [hpos.ne'])
      · have hc_ge : C_unif * min (μ / 2) red.lambdaMinE * μ ≤ c μ := by
          simp only [c, hle, ↓reduceIte, halpha0, zero_add]; exact le_max_right _ _
        calc C_unif = (1 / min (μ / 2) red.lambdaMinE) *
              ((C_unif * min (μ / 2) red.lambdaMinE * μ) / μ) := by
              field_simp [hmin_mu.ne', hpos.ne']
          _ ≤ (1 / min (μ / 2) red.lambdaMinE) * (c μ / μ) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc_ge hμ)
                (one_div_nonneg.mpr hmin_mu.le)
    exact (hunif_bound hN G R zk hzk).trans (mul_le_mul_of_nonneg_right hcoeff hR_nn)

private theorem lemma_adjoint_stability_core {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧ (∀ μ, 0 ≤ μ → 0 ≤ c μ) ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk : DiscreteSpace N r),
        IsDiscreteAdjointSol red G R zk → ∀ {μ : ℝ}, 0 ≤ μ → 0 < red.alpha + μ →
          adjointDiscreteNormSq G hN zk ≤
            (1 / min ((red.alpha + μ) / 2) red.lambdaMinE) * (c μ / (red.alpha + μ)) *
              ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  have hmin_pos : 0 < red.lambdaMinE := red.lambdaMinE_pos hr
  obtain ⟨c_sc, _, _, hc_ge, hsc⟩ := lemma_backward_scaled_to_unscaled hr red hT
  set γ₁ := red.alpha + 1 * red.lambdaMinE
  have hγ₁ : 0 < γ₁ := by linarith only [red.alpha_nonneg, hmin_pos]
  set C_unif := c_sc 1 * ((1 / min (γ₁ / 2) red.lambdaMinE) * (1 / γ₁))
  have hc1_nn : 0 ≤ c_sc 1 := le_trans zero_le_one (hc_ge 1 zero_le_one)
  have hC_pos : 0 < C_unif := mul_pos (lt_of_lt_of_le zero_lt_one (hc_ge 1 zero_le_one))
    (mul_pos (one_div_pos.mpr (lt_min (by linarith only [hγ₁]) hmin_pos)) (one_div_pos.mpr hγ₁))
  refine stability_from_unif hr red (fun {_} _ G R zk => IsDiscreteAdjointSol red G R zk)
    (fun ha {_} hN G R zk hzk =>
      lemma_adjoint_stability_uniform_of_alpha_pos hr hN red ha G R zk hzk)
    ⟨C_unif, hC_pos, fun {N} hN G R zk hzk => ?_⟩
  obtain ⟨zmu, hzmu, _⟩ := existsUnique_discreteAdjointSol (shiftedReduced red 1 zero_le_one) G R
  exact ((adjointDiscreteNormSq_le_full G hN zk).trans
    (hsc hN G R zk zmu zero_le_one hzk hzmu)).trans
    ((mul_le_mul_of_nonneg_left
      (shifted_stability_convA hr red hN G R zmu zero_le_one hγ₁ hzmu) hc1_nn).trans_eq
      (by dsimp only [C_unif]; ring))

/-- **Lemma 3.8 (`lem:adjoint-stability`, Eq. (36))** under repaired Convention A:
for `0 < r` and `0 ≤ T`, there exists `c : ℝ → ℝ` (independent of `G, N, R`) with
`c(μ) → 1` as `μ → 0⁺` and `c(0) = 1`, yielding the discrete adjoint stability bound for all
`μ ≥ 0` with `α + μ > 0`. -/
theorem lemma_adjoint_stability {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk : DiscreteSpace N r),
        IsDiscreteAdjointSol red G R zk → ∀ {μ : ℝ}, 0 ≤ μ → 0 < red.alpha + μ →
          adjointDiscreteNormSq G hN zk ≤
            (1 / min ((red.alpha + μ) / 2) red.lambdaMinE) * (c μ / (red.alpha + μ)) *
              ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  obtain ⟨c, hc_tend, hc0, _, hb⟩ := lemma_adjoint_stability_core hr red hT
  exact ⟨c, hc_tend, hc0, hb⟩

/-- **Lemma 3.8 (`lem:adjoint-stability`, Eq. (36))** under Convention B
(`IsDiscreteAdjointSolZeroLast`). -/
theorem lemma_adjoint_stability_zeroLast {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ → ℝ, Tendsto c (𝓝[≥] 0) (𝓝 1) ∧ c 0 = 1 ∧
      ∀ {N : ℕ} (hN : 0 < N) (G : TimeGrid N T) (R zk : DiscreteSpace N r),
        IsDiscreteAdjointSolZeroLast red G hN R zk → ∀ {μ : ℝ}, 0 ≤ μ → 0 < red.alpha + μ →
          adjointDiscreteNormSq G hN zk ≤
            (1 / min ((red.alpha + μ) / 2) red.lambdaMinE) * (c μ / (red.alpha + μ)) *
              ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i := by
  obtain ⟨c, hc_tend, hc0, hc_nn, hb⟩ := lemma_adjoint_stability_core hr red hT
  refine ⟨c, hc_tend, hc0, fun {N} hN G R zk hzk μ hμ hpos => ?_⟩
  let R' : DiscreteSpace N r := fun i => if i.val + 1 < N then R i else 0
  have hR_le : ∑ i : Fin N, ‖R' i‖ ^ 2 / G.step i ≤ ∑ i : Fin N, ‖R i‖ ^ 2 / G.step i :=
    Finset.sum_le_sum fun i _ => by
      dsimp only [R']; split_ifs
      · exact le_rfl
      · simpa using div_nonneg (sq_nonneg ‖R i‖) (G.step_nonneg i)
  have hmin_pos : 0 < min ((red.alpha + μ) / 2) red.lambdaMinE :=
    lt_min (by linarith only [hpos]) (red.lambdaMinE_pos hr)
  exact (hb hN G R' zk ((isDiscreteAdjointSolZeroLast_iff red G hN R zk).mp hzk) hμ hpos).trans
    (mul_le_mul_of_nonneg_left hR_le
      (mul_nonneg (one_div_nonneg.mpr hmin_pos.le) (div_nonneg (hc_nn μ hμ) hpos.le)))

/-! ### Section 5: Parallel Block-Jacobi Adjoint Approximation -/

/-- **Proposition 5.1 (`prop:contraction`)**:
when `α > 0` and `k > 0`, `Γ(k)` is a strict contraction in the `E₁₁`-energy norm. -/
theorem prop_contraction {r : ℕ} (red : ReducedPHSystem r) (halpha : 0 < red.alpha)
    {k : ℝ} (hk : 0 < k) {v : StateVec r} (hv : v ≠ 0) :
    energyNorm red.E₁₁ (matApply (gammaMat red k) v) < energyNorm red.E₁₁ v := by
  set w := matApply (gammaMat red k) v
  have hlt_sq : energyNormSq red.E₁₁ w < energyNormSq red.E₁₁ v := by
    by_cases hw : w = 0
    · rw [hw, energyNormSq_zero]; exact energyNormSq_pos red.posDef_E₁₁ hv
    · have hid := energyNormSq_gammaMat_identity red hk.le v
      have hS : 0 < ⟪matApply red.S w, w⟫_ℝ := lt_of_lt_of_le
        (mul_pos halpha (sq_pos_of_pos (norm_pos_iff.mpr hw))) (red.alpha_mul_norm_sq_le w)
      have hpos : 0 < 2 * k * ⟪matApply (symPart red.S) w, w⟫_ℝ := by
        rw [inner_matApply_symPart]; exact mul_pos (mul_pos (by norm_num) hk) hS
      linarith only [hid, hpos, energyNormSq_nonneg red.posDef_E₁₁.posSemidef (v - w)]
  rw [energyNorm_def, energyNorm_def]
  exact Real.sqrt_lt_sqrt (energyNormSq_nonneg red.posDef_E₁₁.posSemidef w) hlt_sq

/-- Quantitative contraction factor in the `E₁₁`-norm squared:
`‖Γ(k) v‖_{E₁₁}² ≤ (1 / (1 + 2 k α / λ_max(E₁₁))) ‖v‖_{E₁₁}²`. -/
theorem energyNormSq_gammaMat_le_factor {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    {k : ℝ} (hk : 0 < k) (v : StateVec r) :
    energyNormSq red.E₁₁ (matApply (gammaMat red k) v) ≤
      (1 / (1 + 2 * k * red.alpha / red.lambdaMaxE)) * energyNormSq red.E₁₁ v := by
  set w := matApply (gammaMat red k) v
  have hid := energyNormSq_gammaMat_identity red hk.le v
  have hnn := energyNormSq_nonneg red.posDef_E₁₁.posSemidef (v - w)
  have hS : red.alpha * (energyNormSq red.E₁₁ w / red.lambdaMaxE) ≤
      ⟪matApply (symPart red.S) w, w⟫_ℝ := by
    rw [inner_matApply_symPart]
    have h1 : energyNormSq red.E₁₁ w / red.lambdaMaxE ≤ ‖w‖ ^ 2 :=
      (div_le_iff₀ (red.lambdaMaxE_pos hr)).mpr
        (by rw [mul_comm]; exact red.energyNormSq_le_lambdaMaxE w)
    exact (mul_le_mul_of_nonneg_left h1 red.alpha_nonneg).trans (red.alpha_mul_norm_sq_le w)
  have hmul := mul_le_mul_of_nonneg_left hS (by linarith only [hk] : 0 ≤ 2 * k)
  have hbound : (1 + 2 * k * red.alpha / red.lambdaMaxE) * energyNormSq red.E₁₁ w ≤
      energyNormSq red.E₁₁ v := by
    linarith only [hid, hnn, hmul, show 2 * k * (red.alpha * (energyNormSq red.E₁₁ w /
      red.lambdaMaxE)) = (2 * k * red.alpha / red.lambdaMaxE) * energyNormSq red.E₁₁ w by ring]
  have hfac_pos : 0 < 1 + 2 * k * red.alpha / red.lambdaMaxE :=
    add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (mul_nonneg
      (mul_nonneg zero_le_two hk.le) red.alpha_nonneg) (red.lambdaMaxE_pos hr).le)
  rw [one_div]; exact (le_inv_mul_iff₀ hfac_pos).mpr hbound

/-- Parallel Block-Jacobi iteration `Z^{(ℓ)}` for the discrete adjoint system
(Eq. (50), `eq:jacobi-iteration`), starting from `Z^{(0)} = 0`. -/
noncomputable def blockJacobiIter {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) : ℕ → DiscreteSpace N r
  | 0 => 0
  | ℓ + 1 => fun i =>
      matApply (red.E₁₁ + G.step i • red.Sᵀ)⁻¹
        (R i + if h : i.val + 1 < N then
          matApply red.E₁₁ (blockJacobiIter red G R ℓ ⟨i.val + 1, h⟩) else 0)

@[simp]
theorem blockJacobiIter_zero {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) :
    blockJacobiIter red G R 0 = 0 := by rfl

theorem blockJacobiIter_succ_apply {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R : DiscreteSpace N r) (ℓ : ℕ) (i : Fin N) :
    blockJacobiIter red G R (ℓ + 1) i =
      matApply (red.E₁₁ + G.step i • red.Sᵀ)⁻¹
        (R i + if h : i.val + 1 < N then
          matApply red.E₁₁ (blockJacobiIter red G R ℓ ⟨i.val + 1, h⟩) else 0) := by rfl

/-- One-sweep Block-Jacobi error propagation: at sweep `ℓ + 1`, the last error vanishes and
interior errors propagate backward via `Γ(k_i)`. -/
theorem blockJacobiIter_error_step {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) (hzk : IsDiscreteAdjointSol red G R zk)
    (ℓ : ℕ) :
    (∀ (hN : 0 < N),
      zk ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ -
        blockJacobiIter red G R (ℓ + 1) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = 0) ∧
    (∀ (i : ℕ) (hi : i + 1 < N),
      zk ⟨i, Nat.lt_of_succ_lt hi⟩ -
          blockJacobiIter red G R (ℓ + 1) ⟨i, Nat.lt_of_succ_lt hi⟩ =
        matApply (gammaMat red (G.step ⟨i, Nat.lt_of_succ_lt hi⟩))
          (zk ⟨i + 1, hi⟩ - blockJacobiIter red G R ℓ ⟨i + 1, hi⟩)) := by
  rw [isDiscreteAdjointSol_def] at hzk
  have hinv_sol : ∀ j : Fin N, zk j = matApply (red.E₁₁ + G.step j • red.Sᵀ)⁻¹
      (R j + if h : j.val + 1 < N then matApply red.E₁₁ (zk ⟨j.val + 1, h⟩) else 0) := fun j => by
    have hj := congrFun hzk j; simp only [adjointBlockOp_def] at hj
    have h1 := congrArg (matApply (red.E₁₁ + G.step j • red.Sᵀ)⁻¹) (eq_add_of_sub_eq hj)
    rwa [matApply_inv_step_left red (G.step_nonneg j)] at h1
  refine ⟨fun hN => ?_, fun i hi => ?_⟩
  · have hnot : ¬ ((N - 1) + 1 < N) := by omega
    rw [hinv_sol ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩, blockJacobiIter_succ_apply]
    simp only [hnot, ↓reduceDIte, add_zero, sub_self]
  · let ii : Fin N := ⟨i, Nat.lt_of_succ_lt hi⟩
    have hcond : ii.val + 1 < N := hi
    rw [hinv_sol ii, blockJacobiIter_succ_apply]; simp only [hcond, hi, ↓reduceDIte]
    rw [← matApply_sub, add_sub_add_left_eq_sub, ← matApply_sub, gammaMat_def, matApply_mul]

private theorem blockJacobiIter_error_nilpotent {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) (hzk : IsDiscreteAdjointSol red G R zk) :
    ∀ (ℓ : ℕ) (i : Fin N), N ≤ ℓ + i.val → zk i - blockJacobiIter red G R ℓ i = 0 := by
  intro ℓ; induction ℓ with
  | zero => intro i hi; omega
  | succ ℓ ih =>
      intro i hi
      have hstep := blockJacobiIter_error_step red G R zk hzk ℓ
      by_cases hip : i.val + 1 < N
      · have he := hstep.2 i.val hip
        have hii : (⟨i.val, Nat.lt_of_succ_lt hip⟩ : Fin N) = i := by ext; rfl
        rw [hii] at he
        rw [he, ih ⟨i.val + 1, hip⟩ (by dsimp only; omega), matApply_zero]
      · have hN : 0 < N := Fin.pos i
        rw [show i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ from by ext; dsimp only; omega]
        exact hstep.1 hN

/-- Exact finite-sweep convergence: for all `ℓ ≥ N`, the Block-Jacobi iterate equals the exact
discrete adjoint solution `z_k`. -/
theorem blockJacobiIter_exact_of_ge {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (G : TimeGrid N T) (R zk : DiscreteSpace N r) (hzk : IsDiscreteAdjointSol red G R zk)
    {ℓ : ℕ} (hℓ : N ≤ ℓ) :
    blockJacobiIter red G R ℓ = zk :=
  funext fun i =>
    (sub_eq_zero.mp (blockJacobiIter_error_nilpotent red G R zk hzk ℓ i (by omega))).symm

/-- Maximum `E₁₁`-energy norm across intervals `Fin N` (`0 < N`). -/
noncomputable def maxEnergyNorm {r N : ℕ} (red : ReducedPHSystem r) (hN : 0 < N)
    (v : DiscreteSpace N r) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) (fun i => energyNorm red.E₁₁ (v i))

theorem maxEnergyNorm_def {r N : ℕ} (red : ReducedPHSystem r) (hN : 0 < N)
    (v : DiscreteSpace N r) :
    maxEnergyNorm red hN v = Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      (fun i => energyNorm red.E₁₁ (v i)) := by rfl

/-- Strict per-sweep `E₁₁`-energy contraction whenever `α > 0` and the current error is nonzero. -/
theorem blockJacobiIter_strict_contraction_max {r N : ℕ} {T : ℝ} (red : ReducedPHSystem r)
    (halpha : 0 < red.alpha) (hN : 0 < N) (G : TimeGrid N T) (R zk : DiscreteSpace N r)
    (hzk : IsDiscreteAdjointSol red G R zk) (ℓ : ℕ)
    (hne : zk - blockJacobiIter red G R ℓ ≠ 0) :
    maxEnergyNorm red hN (zk - blockJacobiIter red G R (ℓ + 1)) <
      maxEnergyNorm red hN (zk - blockJacobiIter red G R ℓ) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N, zk j - blockJacobiIter red G R ℓ j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  have hmax_pos : 0 < maxEnergyNorm red hN (zk - blockJacobiIter red G R ℓ) :=
    lt_of_lt_of_le (by rw [energyNorm_def]; exact Real.sqrt_pos.mpr (energyNormSq_pos
      red.posDef_E₁₁ hj₀)) (Finset.le_sup' (fun i =>
      energyNorm red.E₁₁ ((zk - blockJacobiIter red G R ℓ) i)) (Finset.mem_univ j₀))
  rw [maxEnergyNorm_def, Finset.sup'_lt_iff]; intro i _
  have hstep := blockJacobiIter_error_step red G R zk hzk ℓ
  change energyNorm red.E₁₁ (zk i - blockJacobiIter red G R (ℓ + 1) i) < _
  by_cases hip : i.val + 1 < N
  · have he := hstep.2 i.val hip
    rw [show i = ⟨i.val, Nat.lt_of_succ_lt hip⟩ from rfl, he]
    by_cases hzero : zk ⟨i.val + 1, hip⟩ - blockJacobiIter red G R ℓ ⟨i.val + 1, hip⟩ = 0
    · rw [hzero, matApply_zero, energyNorm_zero]; exact hmax_pos
    · exact lt_of_lt_of_le
        (prop_contraction red halpha (G.step_pos ⟨i.val, Nat.lt_of_succ_lt hip⟩) hzero)
        (Finset.le_sup' (fun m => energyNorm red.E₁₁ ((zk - blockJacobiIter red G R ℓ) m))
          (Finset.mem_univ ⟨i.val + 1, hip⟩))
  · rw [show i = ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ from by ext; dsimp only; omega,
      hstep.1 hN, energyNorm_zero]; exact hmax_pos

/-- Generalized minimum Rayleigh quotient `μ_min = α / λ_max(E₁₁)` (Remark 5.2, Eq. (52)). -/
noncomputable def muMin {r : ℕ} (red : ReducedPHSystem r) : ℝ := red.alpha / red.lambdaMaxE

theorem muMin_def {r : ℕ} (red : ReducedPHSystem r) :
    muMin red = red.alpha / red.lambdaMaxE := by rfl

theorem muMin_pos {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r) (halpha : 0 < red.alpha) :
    0 < muMin red := div_pos halpha (red.lambdaMaxE_pos hr)

theorem muMin_mul_energyNormSq_le {r : ℕ} (hr : 0 < r) (red : ReducedPHSystem r)
    (v : StateVec r) :
    muMin red * energyNormSq red.E₁₁ v ≤ ⟪matApply (symPart red.S) v, v⟫_ℝ := by
  have h1 : energyNormSq red.E₁₁ v / red.lambdaMaxE ≤ ‖v‖ ^ 2 :=
    (div_le_iff₀ (red.lambdaMaxE_pos hr)).mpr
      (by rw [mul_comm]; exact red.energyNormSq_le_lambdaMaxE v)
  rw [muMin_def, div_mul_eq_mul_div, mul_div_assoc, inner_matApply_symPart]
  exact (mul_le_mul_of_nonneg_left h1 red.alpha_nonneg).trans (red.alpha_mul_norm_sq_le v)

private theorem complex_toEuclideanLin_apply {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (v : EuclideanSpace ℂ (Fin r)) (i : Fin r) :
    ((M.map (algebraMap ℝ ℂ)).toEuclideanLin v) i =
      ((M.map (algebraMap ℝ ℂ)) *ᵥ v.ofLp) i := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  simp only [Matrix.toLin_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, mul_one]
    exact congrArg (fun w => ((M.map (algebraMap ℝ ℂ)) *ᵥ w) i)
      (funext fun j => by simp [EuclideanSpace.basisFun_repr])
  · intro b _ hbi; simp [EuclideanSpace.single, hbi.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private theorem complex_inner_realMatrix_eq {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ)
    (v : EuclideanSpace ℂ (Fin r)) :
    let vx : StateVec r := WithLp.toLp 2 fun i => (v i).re
    let vy : StateVec r := WithLp.toLp 2 fun i => (v i).im
    (⟪(M.map (algebraMap ℝ ℂ)).toEuclideanLin v, v⟫_ℂ).re =
      ⟪matApply M vx, vx⟫_ℝ + ⟪matApply M vy, vy⟫_ℝ := by
  intro vx vy
  rw [PiLp.inner_apply, Complex.re_sum]
  have hterm : ∀ i : Fin r,
      (inner ℂ (((M.map (algebraMap ℝ ℂ)).toEuclideanLin v) i) (v i)).re =
        (matApply M vx i) * vx i + (matApply M vy i) * vy i := fun i => by
    rw [RCLike.inner_apply, complex_toEuclideanLin_apply, Matrix.mulVec, dotProduct,
      map_sum, Finset.mul_sum, Complex.re_sum, matApply_apply, matApply_apply, Matrix.mulVec,
      Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, Complex.coe_algebraMap, map_mul, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im, vx, vy]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  congr 1 <;> exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem complex_inner_symMatrix_im_zero {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (hM : Mᵀ = M) (v : EuclideanSpace ℂ (Fin r)) :
    (⟪(M.map (algebraMap ℝ ℂ)).toEuclideanLin v, v⟫_ℂ).im = 0 := by
  rw [PiLp.inner_apply, Complex.im_sum]
  have hsum : (∑ i : Fin r, (inner ℂ (((M.map (algebraMap ℝ ℂ)).toEuclideanLin v) i) (v i)).im) =
      ∑ i : Fin r, ∑ j : Fin r, M i j * ((v i).im * (v j).re - (v i).re * (v j).im) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.inner_apply, complex_toEuclideanLin_apply, Matrix.mulVec, dotProduct,
      map_sum, Finset.mul_sum, Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply, Complex.coe_algebraMap, map_mul, Complex.conj_ofReal,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hneg :
      (∑ i : Fin r, ∑ j : Fin r, M i j * ((v i).im * (v j).re - (v i).re * (v j).im)) =
      -(∑ i : Fin r, ∑ j : Fin r, M i j * ((v i).im * (v j).re - (v i).re * (v j).im)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
    have hji : M j i = M i j := congrFun (congrFun hM i) j; rw [hji]; ring
  rw [hsum]; linarith only [hneg]

/-- **Remark 5.2 (`rem:contraction-rate`, Eq. (52), `eq:spectral-radius`)**:
for every complex eigenpair `(λ, v)` of `Γ(k)` with `k > 0` and any generalized Rayleigh
quotient lower bound `μ_min > 0`, `λ ≠ 0`, `Re(σ) ≥ μ_min`, `|λ| = 1 / |1 + k σ|`,
and `|λ| ≤ 1 / (1 + k μ_min)`. -/
theorem remark_contraction_rate_eigenvalue {r : ℕ} (red : ReducedPHSystem r) {k μ_min : ℝ}
    (hk : 0 < k) (hmu_pos : 0 < μ_min)
    (hmu : ∀ v : StateVec r, μ_min * energyNormSq red.E₁₁ v ≤ ⟪matApply (symPart red.S) v, v⟫_ℝ)
    {lam : ℂ} {v : EuclideanSpace ℂ (Fin r)} (hv : v ≠ 0)
    (heig : ((gammaMat red k).map (algebraMap ℝ ℂ)) *ᵥ v.ofLp = lam • v.ofLp) :
    let σ : ℂ :=
      ⟪((red.Sᵀ).map (algebraMap ℝ ℂ)).toEuclideanLin v, v⟫_ℂ /
        ⟪(red.E₁₁.map (algebraMap ℝ ℂ)).toEuclideanLin v, v⟫_ℂ
    lam ≠ 0 ∧ μ_min ≤ σ.re ∧ ‖lam‖ = 1 / ‖1 + (k : ℂ) * σ‖ ∧
      ‖lam‖ ≤ 1 / (1 + k * μ_min) := by
  intro σ
  set EC : Matrix (Fin r) (Fin r) ℂ := red.E₁₁.map (algebraMap ℝ ℂ)
  set STC : Matrix (Fin r) (Fin r) ℂ := red.Sᵀ.map (algebraMap ℝ ℂ)
  set MC : Matrix (Fin r) (Fin r) ℂ := (red.E₁₁ + k • red.Sᵀ).map (algebraMap ℝ ℂ)
  have hMC_eq : MC * ((gammaMat red k).map (algebraMap ℝ ℂ)) = EC := by
    dsimp only [MC, EC]; rw [← Matrix.map_mul, gammaMat_def, ← Matrix.mul_assoc]
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (red.isUnit_adjointStepMatrix hk.le)
    rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hmul : EC *ᵥ v.ofLp = lam • (MC *ᵥ v.ofLp) := by
    have h1 := congrArg (MC *ᵥ ·) heig
    rwa [Matrix.mulVec_mulVec, hMC_eq, Matrix.mulVec_smul] at h1
  have hlam_ne : lam ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hmul
    have hEC_det : IsUnit EC.det := by
      change IsUnit ((algebraMap ℝ ℂ).mapMatrix red.E₁₁).det
      rw [← RingHom.map_det]
      exact ((Matrix.isUnit_iff_isUnit_det _).mp red.posDef_E₁₁.isUnit).map _
    have hinv := congrArg (EC⁻¹ *ᵥ ·) hmul
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hEC_det, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hinv
    exact hv (by ext i; exact congrFun hinv i)
  let vx : StateVec r := WithLp.toLp 2 fun i => (v i).re
  let vy : StateVec r := WithLp.toLp 2 fun i => (v i).im
  have hv_xy : vx ≠ 0 ∨ vy ≠ 0 := by
    by_contra hboth; push Not at hboth
    refine hv (PiLp.ext fun i => Complex.ext ?_ ?_)
    · simpa [vx] using congrArg (fun z : StateVec r => z i) hboth.1
    · simpa [vy] using congrArg (fun z : StateVec r => z i) hboth.2
  set D : ℝ := energyNormSq red.E₁₁ vx + energyNormSq red.E₁₁ vy
  have hD_pos : 0 < D := by
    rcases hv_xy with hx | hy
    · exact add_pos_of_pos_of_nonneg (energyNormSq_pos red.posDef_E₁₁ hx)
        (energyNormSq_nonneg red.posDef_E₁₁.posSemidef vy)
    · exact add_pos_of_nonneg_of_pos (energyNormSq_nonneg red.posDef_E₁₁.posSemidef vx)
        (energyNormSq_pos red.posDef_E₁₁ hy)
  have hE_inner : ⟪EC.toEuclideanLin v, v⟫_ℂ = (D : ℂ) := by
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      have hre := complex_inner_realMatrix_eq red.E₁₁ v
      dsimp only [EC, D] at hre ⊢; rw [hre, energyNormSq_def, energyNormSq_def]
    · simp only [Complex.ofReal_im]
      exact complex_inner_symMatrix_im_zero red.posDef_E₁₁.isHermitian.eq v
  have hS_re : (⟪STC.toEuclideanLin v, v⟫_ℂ).re =
      ⟪matApply (symPart red.S) vx, vx⟫_ℝ + ⟪matApply (symPart red.S) vy, vy⟫_ℝ := by
    have hre := complex_inner_realMatrix_eq red.Sᵀ v
    dsimp only [STC] at hre ⊢
    rw [hre, inner_matApply_transpose_self, inner_matApply_transpose_self,
      inner_matApply_symPart, inner_matApply_symPart]
  have hσ_re : μ_min ≤ σ.re := by
    rw [show σ = ⟪STC.toEuclideanLin v, v⟫_ℂ / (D : ℂ) by dsimp only [σ]; rw [hE_inner],
      Complex.div_ofReal_re, hS_re, le_div_iff₀ hD_pos]
    dsimp only [D]; linarith only [hmu vx, hmu vy]
  have hlin_rel : ((1 / lam - 1) • EC.toEuclideanLin v) = (k : ℂ) • STC.toEuclideanLin v := by
    have hMC_split : MC = EC + (k : ℂ) • STC := by ext i j; simp [MC, EC, STC]
    have hvec : EC *ᵥ v.ofLp = lam • (EC *ᵥ v.ofLp + (k : ℂ) • (STC *ᵥ v.ofLp)) := by
      simpa only [hMC_split, Matrix.add_mulVec, Matrix.smul_mulVec] using hmul
    ext i; have hi := congrFun hvec i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, PiLp.smul_apply] at hi ⊢
    rw [sub_mul, one_div, inv_mul_eq_div, div_sub' hlam_ne, div_eq_iff hlam_ne]
    calc (EC *ᵥ v.ofLp) i - lam * (1 * (EC *ᵥ v.ofLp) i)
        = lam * ((EC *ᵥ v.ofLp) i + (k : ℂ) * (STC *ᵥ v.ofLp) i) -
            lam * (1 * (EC *ᵥ v.ofLp) i) := by rw [← hi]
      _ = (k : ℂ) * (STC *ᵥ v.ofLp) i * lam := by ring
  have hinner_eq : star (1 / lam - 1) * (D : ℂ) = (k : ℂ) * ⟪STC.toEuclideanLin v, v⟫_ℂ := by
    have h1 := congrArg (inner ℂ · v) hlin_rel
    rwa [inner_smul_left, inner_smul_left, hE_inner, Complex.conj_ofReal] at h1
  have hstar_inv : star (1 / lam) = 1 + (k : ℂ) * σ := by
    have hD_c : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have h1 : star (1 / lam - 1) = (k : ℂ) * σ := by
      dsimp only [σ]; rw [hE_inner]
      rw [← mul_div_cancel_right₀ (star (1 / lam - 1)) hD_c, hinner_eq, mul_div_assoc]
    rw [star_sub, star_one] at h1; exact sub_eq_iff_eq_add'.mp h1
  have hnorm_eq : ‖lam‖ = 1 / ‖1 + (k : ℂ) * σ‖ := by
    have h1 : ‖star (1 / lam)‖ = ‖1 + (k : ℂ) * σ‖ := congrArg norm hstar_inv
    rw [norm_star, norm_div, norm_one] at h1; rw [← h1, one_div_one_div]
  have hnorm_le : ‖lam‖ ≤ 1 / (1 + k * μ_min) := by
    have hre_le : 1 + k * μ_min ≤ (1 + (k : ℂ) * σ).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      linarith only [mul_le_mul_of_nonneg_left hσ_re hk.le]
    rw [hnorm_eq]
    exact one_div_le_one_div_of_le (by positivity) (hre_le.trans (Complex.re_le_norm _))
  exact ⟨hlam_ne, hσ_re, hnorm_eq, hnorm_le⟩

end

end Papers.arxiv_2605_14082
