module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05239.Dualisation
public import Papers.arxiv_2603_05239.StateSpaceSRG

import Mathlib.Algebra.Order.Star.Real

/-!
# Robust Scaled Relative Graphs from Noisy Data Trajectories

Formalizes the robust gain LMI bounds and SRG over-approximations of Theorem 3, the Section V
Euclidean noise-ball
inclusion (`noiseBall_mem_noiseSet`), and a minimal counterexample refuting the printed
truncated-operator claim in Theorem 3 part 4 while certifying its $\ell_2$-operator repair.

## Main declarations

- `robustGainLMI`, `robustGainLMI_def`, `robustGainLMI_isSymm`, `quadForm_robustGainLMI_eq`:
  robust data-driven gain LMI matrix and quadratic-form expansion.
- `exists_differenceOp_of_isLagUpperBound`, `arx_mem_consistentModelSet_of_noisy`:
  difference-operator realization and consistent model set membership.
- `robustMaxGain_truncL2Op_le`, `robustMinGain_truncL2Op_ge`, `robustMaxGain_l2Op_le`,
  `robustMinGain_l2Op_ge`, `setLimit_linearSRG_truncL2Op_subset_robust`,
  `closure_linearSRG_l2Op_subset_robust`: robust data-driven gain bounds and SRG
  over-approximations (Theorem 3 + Remark 2).
- `noiseBall_mem_noiseSet`: Euclidean noise-ball membership in `NoiseSet` (Section V).
- `counterexample_robustMinGain_trunc_indefinite`: minimal 1-step delay counterexample to the
  printed fourth part of Theorem 3 with indefinite `P`.

## Source correspondence

Corresponds to Section IV (`sections/results.tex:254-470`, Theorem 3 at
`sections/results.tex:358-361`, Remark 2 at `sections/results.tex:245-247`) and Section V
(`sections/examples.tex:9`) of Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs
of Discrete-time LTI Systems from Data*, `arXiv:2603.05239v2`.

## Formalization Notes

In `sections/results.tex:359` (`arXiv:2603.05239v2`, Theorem 3), dropping `P ⪰ 0` in the
minimum-gain case is printed as `minGain (T^τ) ≥ ζ` instead of `minGain T ≥ ζ`.
`robustMinGain_l2Op_ge` proves `ζ ≤ minGain (l2Op sys)`, and
`counterexample_robustMinGain_trunc_indefinite` refutes the printed `T^τ` inequality on a minimal
1-step delay system.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 4: Robust Gain LMIs, Theorem 3, and Robust SRG Over-Approximations -/

section RobustGainLMIs

private lemma posSemidef_real_iff' {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ} :
    M.PosSemidef ↔ M.IsSymm ∧ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; rfl

private lemma mulVec_dotProduct_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) (v : κ → ℝ) (z : ι → ℝ) : (M *ᵥ v) ⬝ᵥ z = v ⬝ᵥ (Mᵀ *ᵥ z) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma isUnit_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h1 : A * B = 1) : IsUnit A := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h1, Matrix.det_one]
  exact (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hdet)

private lemma eq_nonsing_inv_of_mul_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (h1 : A * B = 1) : A⁻¹ = B := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_of_mul_eq_one h1)
  calc A⁻¹ = A⁻¹ * (A * B) := by rw [h1, Matrix.mul_one]
    _ = (A⁻¹ * A) * B := (Matrix.mul_assoc _ _ _).symm
    _ = B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]

private lemma isUnit_transpose_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (h : IsUnit A) : IsUnit Aᵀ := by
  obtain ⟨u, rfl⟩ := h
  exact isUnit_of_mul_eq_one (by rw [← Matrix.transpose_mul, u.inv_mul, Matrix.transpose_one])

private lemma fromCols_mul_fromRows_eq {α β γ δ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (C : Matrix β δ ℝ) (D : Matrix γ δ ℝ) :
    Matrix.fromCols A B * Matrix.fromRows C D = A * C + B * D := by
  ext i j; simp only [Matrix.fromCols, Matrix.fromRows, Matrix.mul_apply, Matrix.add_apply,
    Fintype.sum_sum_type]; rfl

private lemma fromCols_mul_fromBlocks {α β γ δ ε : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ)
    (M₁₁ : Matrix β δ ℝ) (M₁₂ : Matrix β ε ℝ) (M₂₁ : Matrix γ δ ℝ) (M₂₂ : Matrix γ ε ℝ) :
    Matrix.fromCols A B * Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ =
      Matrix.fromCols (A * M₁₁ + B * M₂₁) (A * M₁₂ + B * M₂₂) := by
  ext i (j | j) <;>
    simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma fromBlocks_mul_fromRows {α β γ δ ε : Type*} [Fintype γ] [Fintype δ]
    (M₁₁ : Matrix α γ ℝ) (M₁₂ : Matrix α δ ℝ) (M₂₁ : Matrix β γ ℝ) (M₂₂ : Matrix β δ ℝ)
    (C : Matrix γ ε ℝ) (D : Matrix δ ε ℝ) :
    Matrix.fromBlocks M₁₁ M₁₂ M₂₁ M₂₂ * Matrix.fromRows C D =
      Matrix.fromRows (M₁₁ * C + M₁₂ * D) (M₂₁ * C + M₂₂ * D) := by
  ext (i | i) j <;>
    · simp only [Matrix.fromBlocks, Matrix.fromRows, Matrix.mul_apply, Fintype.sum_sum_type]; rfl

private lemma transpose_fromRows_eq {α β γ : Type*} (A : Matrix α γ ℝ) (B : Matrix β γ ℝ) :
    (Matrix.fromRows A B)ᵀ = Matrix.fromCols Aᵀ Bᵀ := by ext i (j | j) <;> rfl

private lemma transpose_fromCols_eq {α β γ : Type*} (A : Matrix α β ℝ) (B : Matrix α γ ℝ) :
    (Matrix.fromCols A B)ᵀ = Matrix.fromRows Aᵀ Bᵀ := by ext (i | i) j <;> rfl

private lemma unit_mul_inv_conj_eq_one {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {L : Matrix α β ℝ} {M R : Matrix β β ℝ} {Linv : Matrix β α ℝ}
    (hL : L * Linv = 1) (hR : Linv * L = 1) (hM : M * R = 1) :
    (L * M * Lᵀ) * (Linvᵀ * R * Linv) = 1 := by
  calc (L * M * Lᵀ) * (Linvᵀ * R * Linv)
    _ = L * (M * ((Linv * L)ᵀ * R)) * Linv := by
      rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hR, Matrix.transpose_one, Matrix.one_mul, hM, Matrix.mul_one, hL]

private lemma fromCols_mulVec_sumElim {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix α γ ℝ) (x : β → ℝ) (y : γ → ℝ) :
    Matrix.fromCols A B *ᵥ Sum.elim x y = A *ᵥ x + B *ᵥ y := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.fromCols, Fintype.sum_sum_type, Pi.add_apply]
  rfl

private lemma fromRows_mulVec_eq {α β γ : Type*} [Fintype γ]
    (A : Matrix α γ ℝ) (B : Matrix β γ ℝ) (z : γ → ℝ) :
    Matrix.fromRows A B *ᵥ z = Sum.elim (A *ᵥ z) (B *ᵥ z) := by ext (i | i) <;> rfl

private lemma sumElim_dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (x₁ x₂ : α → ℝ) (y₁ y₂ : β → ℝ) :
    Sum.elim x₁ y₁ ⬝ᵥ Sum.elim x₂ y₂ = x₁ ⬝ᵥ x₂ + y₁ ⬝ᵥ y₂ := by
  simp only [dotProduct, Fintype.sum_sum_type]; rfl

private lemma fromBlocks_mulVec_sumElim {α β γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix α γ ℝ) (B : Matrix α δ ℝ) (C : Matrix β γ ℝ) (D : Matrix β δ ℝ)
    (x : γ → ℝ) (y : δ → ℝ) :
    Matrix.fromBlocks A B C D *ᵥ Sum.elim x y = Sum.elim (A *ᵥ x + B *ᵥ y) (C *ᵥ x + D *ᵥ y) := by
  ext (i | i) <;>
    · simp only [Matrix.mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type]; rfl

private def robustOuterMat (m l : ℕ) :
    Matrix ((ExtIdx m l ⊕ ExtIdx m l) ⊕ (Fin m ⊕ Fin m)) ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ℝ :=
  Matrix.fromRows
    (Matrix.fromBlocks (Matrix.fromCols (1 : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) 0) 0
      (Matrix.fromCols (extShiftA0 m l) (extShiftB0 m l)) (extOutputInject m l))
    (Matrix.fromBlocks
      (Matrix.fromCols (0 : Matrix (Fin m) (ExtIdx m l) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)) 0
      0 (1 : Matrix (Fin m) (Fin m) ℝ))

/-- Robust data-driven gain LMI matrix (Eq. (50), `sections/results.tex:363`) on
`((ExtIdx m l ⊕ Fin m) ⊕ Fin m)`. -/
noncomputable def robustGainLMI {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ)
    (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (Λ Ψ : Matrix (Fin m) (Fin m) ℝ) (τ_mult : ℝ) :
    Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ℝ :=
  (robustOuterMat m l)ᵀ *
    Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 P) 0 0 (Matrix.fromBlocks Λ 0 0 Ψ) *
    robustOuterMat m l - τ_mult • dualNoiseBlock u y B_v Q S R

/-- Definitional unfolding of `robustGainLMI`. -/
theorem robustGainLMI_def {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ)
    (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (Λ Ψ : Matrix (Fin m) (Fin m) ℝ) (τ_mult : ℝ) :
    robustGainLMI u y B_v Q S R P Λ Ψ τ_mult =
      (Matrix.fromRows
        (Matrix.fromBlocks (Matrix.fromCols (1 : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) 0) 0
          (Matrix.fromCols (extShiftA0 m l) (extShiftB0 m l)) (extOutputInject m l))
        (Matrix.fromBlocks
          (Matrix.fromCols (0 : Matrix (Fin m) (ExtIdx m l) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)) 0
          0 (1 : Matrix (Fin m) (Fin m) ℝ)))ᵀ *
      Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 P) 0 0 (Matrix.fromBlocks Λ 0 0 Ψ) *
      Matrix.fromRows
        (Matrix.fromBlocks (Matrix.fromCols (1 : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) 0) 0
          (Matrix.fromCols (extShiftA0 m l) (extShiftB0 m l)) (extOutputInject m l))
        (Matrix.fromBlocks
          (Matrix.fromCols (0 : Matrix (Fin m) (ExtIdx m l) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ)) 0
          0 (1 : Matrix (Fin m) (Fin m) ℝ)) -
      τ_mult • dualNoiseBlock u y B_v Q S R := by rw [robustGainLMI, robustOuterMat]

/-- Symmetry of `robustGainLMI` when `Q`, `R`, `P`, `Λ`, and `Ψ` are symmetric. -/
theorem robustGainLMI_isSymm {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQ : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hR : R.IsSymm)
    {P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ} (hP : P.IsSymm)
    {Λ Ψ : Matrix (Fin m) (Fin m) ℝ} (hΛ : Λ.IsSymm) (hΨ : Ψ.IsSymm) (τ_mult : ℝ) :
    (robustGainLMI u y B_v Q S R P Λ Ψ τ_mult).IsSymm := by
  rw [robustGainLMI, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul]
  have hDual : (dualNoiseBlock u y B_v Q S R)ᵀ = dualNoiseBlock u y B_v Q S R := by
    rw [dualNoiseBlock_def, Matrix.transpose_nonsing_inv,
      (primalNoiseBlock_isSymm u y B_v hQ S hR).eq]
  have hW : (Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 P) 0 0 (Matrix.fromBlocks Λ 0 0 Ψ))ᵀ =
      Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 P) 0 0 (Matrix.fromBlocks Λ 0 0 Ψ) := by
    simp [Matrix.fromBlocks_transpose, hP.eq, hΛ.eq, hΨ.eq]
  rw [hDual, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hW,
    Matrix.mul_assoc]

/-- Quadratic-form expansion of `robustGainLMI` on `z = Sum.elim (Sum.elim ξ u₀) y₀`. -/
theorem quadForm_robustGainLMI_eq {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ)
    (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (Λ Ψ : Matrix (Fin m) (Fin m) ℝ) (τ_mult : ℝ)
    (ξ : ExtIdx m l → ℝ) (u₀ y₀ : Fin m → ℝ) :
    let z := Sum.elim (Sum.elim ξ u₀) y₀
    let ξ_next := extShiftA0 m l *ᵥ ξ + extShiftB0 m l *ᵥ u₀ + extOutputInject m l *ᵥ y₀
    z ⬝ᵥ (robustGainLMI u y B_v Q S R P Λ Ψ τ_mult *ᵥ z) =
      ξ_next ⬝ᵥ (P *ᵥ ξ_next) - ξ ⬝ᵥ (P *ᵥ ξ) + u₀ ⬝ᵥ (Λ *ᵥ u₀) + y₀ ⬝ᵥ (Ψ *ᵥ y₀) -
        τ_mult * (z ⬝ᵥ (dualNoiseBlock u y B_v Q S R *ᵥ z)) := by
  intro z ξ_next
  rw [robustGainLMI, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul]
  let weights := Matrix.fromBlocks (Matrix.fromBlocks (-P) 0 0 P) 0 0 (Matrix.fromBlocks Λ 0 0 Ψ)
  have hquad : z ⬝ᵥ (((robustOuterMat m l)ᵀ * weights * robustOuterMat m l) *ᵥ z) =
      (robustOuterMat m l *ᵥ z) ⬝ᵥ (weights *ᵥ (robustOuterMat m l *ᵥ z)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
      mulVec_dotProduct_eq (robustOuterMat m l)ᵀ _ z, Matrix.transpose_transpose, dotProduct_comm]
  have hout : robustOuterMat m l *ᵥ z = Sum.elim (Sum.elim ξ ξ_next) (Sum.elim u₀ y₀) := by
    dsimp [robustOuterMat, z, ξ_next]; rw [fromRows_mulVec_eq, fromBlocks_mulVec_sumElim,
      fromBlocks_mulVec_sumElim, fromCols_mulVec_sumElim, fromCols_mulVec_sumElim,
      fromCols_mulVec_sumElim]; simp [add_assoc]
  have hw : weights *ᵥ Sum.elim (Sum.elim ξ ξ_next) (Sum.elim u₀ y₀) =
      Sum.elim (Sum.elim ((-P) *ᵥ ξ) (P *ᵥ ξ_next)) (Sum.elim (Λ *ᵥ u₀) (Ψ *ᵥ y₀)) := by
    dsimp [weights]
    rw [fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim, fromBlocks_mulVec_sumElim]; simp
  rw [hquad, hout, hw, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim,
    sumElim_dotProduct_sumElim, Matrix.neg_mulVec, dotProduct_neg]; ring

/-- Every state-space system `sys` with `IsLagUpperBound sys.A sys.C l` admits a difference-operator
(`ARXCoefficients m l`) representation matching all zero-initial-state trajectories (`Koch22`,
Lemma 3, Eq. (33), `sections/results.tex:259`). -/
theorem exists_differenceOp_of_isLagUpperBound {n m l : ℕ} (sys : StateSpaceSystem n m)
    (hlag : IsLagUpperBound sys.A sys.C l) :
    ∃ arx : ARXCoefficients m l, arx.coeffD = sys.D ∧
      ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
        outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k := by
  obtain ⟨arx, _, hD, htraj⟩ :=
    exists_arxCoefficients_of_isLagUpperBound sys.A sys.B sys.C sys.D hlag
  exact ⟨arx, hD, fun u_z k ↦ ((htraj (stateSeq sys 0 u_z) u_z (outputSeq sys 0 u_z)
    (stateSeq_zero sys 0 u_z) (stateSeq_succ sys 0 u_z) (outputSeq_apply sys 0 u_z)).2 k).2⟩

/-- If `(u, y)` satisfies the noisy difference-operator equation (Eq. (34),
`sections/results.tex:267`) with noise matrix `V ∈ NoiseSet Q S R`, then
`(arxToCtilde arx, arxToDtilde arx)` belongs to `ConsistentModelSet u y B_v Q S R`. -/
theorem arx_mem_consistentModelSet_of_noisy {m m_v l N : ℕ} (arx : ARXCoefficients m l)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} {S : Matrix (Fin (N - l)) (Fin m_v) ℝ}
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} {V : Matrix (Fin m_v) (Fin (N - l)) ℝ}
    (hV : V ∈ NoiseSet Q S R) (hNoisy : ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j) :
    (arxToCtilde arx, arxToDtilde arx) ∈ ConsistentModelSet u y B_v Q S R := by
  rw [mem_consistentModelSet_iff]
  refine ⟨V, hV, Matrix.ext fun i j ↦ ?_⟩
  rw [dataYXi_apply, congrFun (hNoisy j) i, ← arxToCtilde_mulVec_add arx u y (l + j.1)]
  simp [Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, dataXi_apply, dataUXi_apply]

private lemma robust_telescope_le {m m_v l N : ℕ} (arx : ARXCoefficients m l)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} {S : Matrix (Fin (N - l)) (Fin m_v) ℝ}
    {R : Matrix (Fin m_v) (Fin m_v) ℝ}
    (hDual : (arxToCtilde arx, arxToDtilde arx) ∈ DualQMISet u y B_v Q S R)
    {P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ} {Λ Ψ : Matrix (Fin m) (Fin m) ℝ} {τ_mult : ℝ}
    (hτ : 0 ≤ τ_mult) (hLMI : (-robustGainLMI u y B_v Q S R P Λ Ψ τ_mult).PosSemidef)
    (u_z y_z : ℕ → Fin m → ℝ) (htraj : ∀ k, y_z k = arxOutputMap arx u_z y_z k) (K : ℕ) :
    let ξ := extendedStateVec u_z y_z l
    ξ K ⬝ᵥ (P *ᵥ ξ K) +
      ∑ k ∈ Finset.range K, (u_z k ⬝ᵥ (Λ *ᵥ u_z k) + y_z k ⬝ᵥ (Ψ *ᵥ y_z k)) ≤ 0 := by
  intro ξ; rw [mem_dualQMISet_iff] at hDual
  have hstep : ∀ k : ℕ, ξ (k + 1) ⬝ᵥ (P *ᵥ ξ (k + 1)) - ξ k ⬝ᵥ (P *ᵥ ξ k) +
      u_z k ⬝ᵥ (Λ *ᵥ u_z k) + y_z k ⬝ᵥ (Ψ *ᵥ y_z k) ≤ 0 := fun k ↦ by
    let w := Sum.elim (ξ k) (u_z k); let z := Sum.elim w (y_z k)
    let G := Matrix.fromRows (1 : Matrix (ExtIdx m l ⊕ Fin m) (ExtIdx m l ⊕ Fin m) ℝ)
      (Matrix.fromCols (arxToCtilde arx) (arxToDtilde arx))
    have hGw : G *ᵥ w = z := by
      dsimp [G, w, z]; rw [fromRows_mulVec_eq, Matrix.one_mulVec, fromCols_mulVec_sumElim,
        arxToCtilde_mulVec_add, ← htraj k]
    have hDual_z : z ⬝ᵥ (dualNoiseBlock u y B_v Q S R *ᵥ z) ≤ 0 := by
      have h := (posSemidef_real_iff'.mp hDual).2 w
      rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hGw,
        dotProduct_comm, mulVec_dotProduct_eq Gᵀ _ w, Matrix.transpose_transpose, hGw,
        dotProduct_comm] at h; linarith
    have hLMI_z : z ⬝ᵥ (robustGainLMI u y B_v Q S R P Λ Ψ τ_mult *ᵥ z) ≤ 0 := by
      have h := (posSemidef_real_iff'.mp hLMI).2 z
      rw [Matrix.neg_mulVec, dotProduct_neg] at h; linarith
    have hquad := quadForm_robustGainLMI_eq u y B_v Q S R P Λ Ψ τ_mult (ξ k) (u_z k) (y_z k)
    dsimp only at hquad; rw [← extendedStateVec_succ_eq_extShift u_z y_z k] at hquad
    change z ⬝ᵥ (robustGainLMI u y B_v Q S R P Λ Ψ τ_mult *ᵥ z) = _ at hquad
    linarith [mul_nonpos_of_nonneg_of_nonpos hτ hDual_z]
  induction K with
  | zero =>
    have h0 : extendedStateVec u_z y_z l 0 = 0 := by
      ext (⟨i, c⟩ | ⟨i, c⟩) <;>
        [rw [extendedStateVec_inl]; rw [extendedStateVec_inr]] <;>
        · rw [laggedSlice_eq_zeroPadSeq, zeroPadSeq_of_neg _ (by omega)]; rfl
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    dsimp only [ξ]; rw [h0, Matrix.mulVec_zero, dotProduct_zero]
  | succ K ih => rw [Finset.sum_range_succ]; linarith [hstep K]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun K ↦ ∑ i ∈ s, f i K) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_quadForm_extendedStateVec_zero {m l : ℕ}
    (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (u_z y_z : ℕ → Fin m → ℝ)
    (hu : Summable (fun k ↦ u_z k ⬝ᵥ u_z k)) (hy : Summable (fun k ↦ y_z k ⬝ᵥ y_z k)) :
    Tendsto (fun K ↦ extendedStateVec u_z y_z l K ⬝ᵥ (P *ᵥ extendedStateVec u_z y_z l K))
      atTop (𝓝 0) := by
  have hcoord : ∀ {f : ℕ → Fin m → ℝ}, Summable (fun k ↦ f k ⬝ᵥ f k) →
      ∀ c : Fin m, Tendsto (fun k ↦ f k c) atTop (𝓝 0) := fun {f} hf c ↦ by
    have hsq := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      change f k c ^ 2 ≤ ∑ i : Fin m, f k i * f k i; rw [sq]
      exact Finset.single_le_sum (fun d _ ↦ mul_self_nonneg (f k d)) (Finset.mem_univ c)) hf
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.norm_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq.tendsto_atTop_zero
  have hξ : ∀ r : ExtIdx m l, Tendsto (fun K ↦ extendedStateVec u_z y_z l K r) atTop (𝓝 0) := by
    rintro (⟨i, c⟩ | ⟨i, c⟩) <;> refine (tendsto_add_atTop_iff_nat l).mp ?_
    · simp_rw [extendedStateVec_add_inl]; exact (tendsto_add_atTop_iff_nat i.1).mpr (hcoord hu c)
    · simp_rw [extendedStateVec_add_inr]; exact (tendsto_add_atTop_iff_nat i.1).mpr (hcoord hy c)
  have hsum : (fun K ↦ extendedStateVec u_z y_z l K ⬝ᵥ (P *ᵥ extendedStateVec u_z y_z l K)) =
      fun K ↦ ∑ r : ExtIdx m l, extendedStateVec u_z y_z l K r *
        ∑ s : ExtIdx m l, P r s * extendedStateVec u_z y_z l K s := by
    ext K; simp only [dotProduct, Matrix.mulVec]
  have hrow : ∀ r : ExtIdx m l,
      Tendsto (fun K ↦ ∑ s : ExtIdx m l, P r s * extendedStateVec u_z y_z l K s) atTop (𝓝 0) :=
    fun r ↦ tendsto_finset_sum_zero Finset.univ _ fun s _ ↦ by
      simpa only [mul_zero] using (tendsto_const_nhds (x := P r s)).mul (hξ s)
  rw [hsum]; refine tendsto_finset_sum_zero Finset.univ _ fun r _ ↦ ?_
  simpa only [mul_zero] using (hξ r).mul (hrow r)

private lemma robust_trunc_supply_le {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) (r q : ℝ)
    {P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ} {τ_mult : ℝ} (hP : P.PosSemidef) (hτ : 0 ≤ τ_mult)
    (hLMI : (-robustGainLMI u y B_v Q S R P (r • 1) (q • 1) τ_mult).PosSemidef)
    (K : ℕ) (u_z : ℕ → Fin m → ℝ) :
    r * ∑ k ∈ Finset.range K, (u_z k ⬝ᵥ u_z k) +
      q * ∑ k ∈ Finset.range K, (outputSeq sys 0 u_z k ⬝ᵥ outputSeq sys 0 u_z k) ≤ 0 := by
  obtain ⟨V, hV, hVeq⟩ := hNoisy
  have htel := robust_telescope_le arx u y B_v (consistentModelSet_subset_dualQMISet u y B_v
    hQsymm S hRsymm hQneg hUnit (arx_mem_consistentModelSet_of_noisy arx u y B_v hV hVeq))
    hτ hLMI u_z (outputSeq sys 0 u_z) (hArx u_z) K
  have hP_nn := (posSemidef_real_iff'.mp hP).2 (extendedStateVec u_z (outputSeq sys 0 u_z) l K)
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum] at htel; linarith

private lemma robust_l2_supply_le {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) (r q : ℝ)
    {P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ} {τ_mult : ℝ} (hτ : 0 ≤ τ_mult)
    (hLMI : (-robustGainLMI u y B_v Q S R P (r • 1) (q • 1) τ_mult).PosSemidef)
    (u_z : ℕ → Fin m → ℝ) (hu : Summable (fun k ↦ u_z k ⬝ᵥ u_z k))
    (hy : Summable (fun k ↦ outputSeq sys 0 u_z k ⬝ᵥ outputSeq sys 0 u_z k)) :
    r * ∑' k, (u_z k ⬝ᵥ u_z k) +
      q * ∑' k, (outputSeq sys 0 u_z k ⬝ᵥ outputSeq sys 0 u_z k) ≤ 0 := by
  obtain ⟨V, hV, hVeq⟩ := hNoisy
  have hDual := consistentModelSet_subset_dualQMISet u y B_v hQsymm S hRsymm hQneg hUnit
    (arx_mem_consistentModelSet_of_noisy arx u y B_v hV hVeq)
  let y_z := outputSeq sys 0 u_z
  have hsum_lim : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
      (r * (u_z k ⬝ᵥ u_z k) + q * (y_z k ⬝ᵥ y_z k)))
      atTop (𝓝 (r * ∑' k, (u_z k ⬝ᵥ u_z k) + q * ∑' k, (y_z k ⬝ᵥ y_z k))) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hu.mul_left r).tsum_add (hy.mul_left q)]
    exact ((hu.mul_left r).add (hy.mul_left q)).hasSum.tendsto_sum_nat
  have htot := (tendsto_quadForm_extendedStateVec_zero P u_z y_z hu hy).add hsum_lim
  rw [zero_add] at htot
  exact le_of_tendsto htot (Eventually.of_forall fun K ↦ by
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
      robust_telescope_le arx u y B_v hDual hτ hLMI u_z y_z (hArx u_z) K)

/-- **Theorem 3, Part 1** (`sections/results.tex:358-361`, truncated maximum gain): under
Assumption 1 and invertibility of `primalNoiseBlock`, feasibility of `robustGainLMI` with `P ⪰ 0`,
`τ_mult ≥ 0`, `Λ = -γ^2 I`, and `Ψ = I` yields `⨆ τ, maxGain (truncL2Op sys (τ + 1)) ≤ γ`. -/
theorem robustMaxGain_truncL2Op_le {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) {γ : ℝ≥0}
    (hFeas : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ), P.PosSemidef ∧ 0 ≤ τ_mult ∧
      (-robustGainLMI u y B_v Q S R P (-((γ : ℝ) ^ 2) • 1) 1 τ_mult).PosSemidef) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ (γ : ℝ≥0∞) := by
  obtain ⟨P, τ_mult, hP, hτ, hLMI⟩ := hFeas; rw [maxGain_truncL2Op_iSup_le_iff]; intro K u_z
  linarith [robust_trunc_supply_le sys arx hArx u y B_v hQsymm S hRsymm hQneg hNoisy hUnit
    (-((γ : ℝ) ^ 2)) 1 hP hτ (by simpa using hLMI) K u_z]

/-- **Theorem 3, Part 2** (`sections/results.tex:358-361`, truncated minimum gain): under
Assumption 1 and invertibility of `primalNoiseBlock`, feasibility of `robustGainLMI` with `P ⪰ 0`,
`τ_mult ≥ 0`, `Λ = ζ^2 I`, and `Ψ = -I` yields `ζ ≤ ⨅ τ, minGain (truncL2Op sys (τ + 1))`. -/
theorem robustMinGain_truncL2Op_ge {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) {ζ : ℝ≥0}
    (hFeas : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ), P.PosSemidef ∧ 0 ≤ τ_mult ∧
      (-robustGainLMI u y B_v Q S R P (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef) :
    (ζ : ℝ≥0∞) ≤ ⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1)) := by
  obtain ⟨P, τ_mult, hP, hτ, hLMI⟩ := hFeas; rw [le_minGain_truncL2Op_iInf_iff]; intro K u_z
  linarith [robust_trunc_supply_le sys arx hArx u y B_v hQsymm S hRsymm hQneg hNoisy hUnit
    ((ζ : ℝ) ^ 2) (-1) hP hτ (by simpa using hLMI) K u_z]

/-- **Theorem 3, Part 3** (`sections/results.tex:358-361`, $\ell_2$ maximum gain): dropping
`P ⪰ 0` (`P = Pᵀ`), feasibility of `robustGainLMI` with `τ_mult ≥ 0`, `Λ = -γ^2 I`, and `Ψ = I`
yields `maxGain (l2Op sys) ≤ γ`. -/
theorem robustMaxGain_l2Op_le {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) {γ : ℝ≥0}
    (hFeas : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ), P.IsSymm ∧ 0 ≤ τ_mult ∧
      (-robustGainLMI u y B_v Q S R P (-((γ : ℝ) ^ 2) • 1) 1 τ_mult).PosSemidef) :
    maxGain (l2Op sys) ≤ (γ : ℝ≥0∞) := by
  obtain ⟨P, τ_mult, _, hτ, hLMI⟩ := hFeas; rw [maxGain_l2Op_le_iff]; intro u_z hu hy
  linarith [robust_l2_supply_le sys arx hArx u y B_v hQsymm S hRsymm hQneg hNoisy hUnit
    (-((γ : ℝ) ^ 2)) 1 hτ (by simpa using hLMI) u_z hu hy]

/-- **Theorem 3, Part 4 (repaired)** (`sections/results.tex:359`, $\ell_2$ minimum gain): dropping
`P ⪰ 0` (`P = Pᵀ`), feasibility of `robustGainLMI` with `τ_mult ≥ 0`, `Λ = ζ^2 I`, and `Ψ = -I`
yields `ζ ≤ minGain (l2Op sys)` (repairing the printed `T^τ` typo at `sections/results.tex:359`).
-/
theorem robustMinGain_l2Op_ge {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) {ζ : ℝ≥0}
    (hFeas : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ), P.IsSymm ∧ 0 ≤ τ_mult ∧
      (-robustGainLMI u y B_v Q S R P (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef) :
    (ζ : ℝ≥0∞) ≤ minGain (l2Op sys) := by
  obtain ⟨P, τ_mult, _, hτ, hLMI⟩ := hFeas; rw [le_minGain_l2Op_iff]; intro u_z hu hy
  linarith [robust_l2_supply_le sys arx hArx u y B_v hQsymm S hRsymm hQneg hNoisy hUnit
    ((ζ : ℝ) ^ 2) (-1) hτ (by simpa using hLMI) u_z hu hy]

private def shiftARX {m l : ℕ} (arx : ARXCoefficients m l) (α : ℝ) : ARXCoefficients m l where
  coeffA := arx.coeffA; coeffB := fun i ↦ arx.coeffB i - α • arx.coeffA i
  coeffD := arx.coeffD - α • 1

private lemma arxOutputMap_shiftARX {m l : ℕ} (arx : ARXCoefficients m l) (α : ℝ)
    (u y : ℕ → Fin m → ℝ) (k : ℕ) :
    arxOutputMap (shiftARX arx α) u (fun t ↦ y t - α • u t) k =
      arxOutputMap arx u y k - α • u k := by
  have hlag : ∀ i : Fin l, laggedSlice (fun t ↦ y t - α • u t) l k i =
      laggedSlice y l k i - α • laggedSlice u l k i := fun i ↦ by
    rw [laggedSlice_eq_zeroPadSeq, laggedSlice_eq_zeroPadSeq, laggedSlice_eq_zeroPadSeq]
    by_cases ht : (0 : ℤ) ≤ (k : ℤ) - l + i.1
    · rw [zeroPadSeq_of_nonneg _ ht, zeroPadSeq_of_nonneg _ ht, zeroPadSeq_of_nonneg _ ht]
    · simp_rw [zeroPadSeq_of_neg _ (not_le.mp ht)]; simp
  rw [arxOutputMap_def, arxOutputMap_def]; dsimp [shiftARX]
  simp_rw [hlag, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  rw [Finset.sum_congr rfl fun i _ ↦ show (arx.coeffB i *ᵥ laggedSlice u l k i -
      α • arx.coeffA i *ᵥ laggedSlice u l k i) - (arx.coeffA i *ᵥ laggedSlice y l k i -
        α • arx.coeffA i *ᵥ laggedSlice u l k i) =
      arx.coeffB i *ᵥ laggedSlice u l k i - arx.coeffA i *ᵥ laggedSlice y l k i from by abel]
  abel

private lemma shiftARX_spec {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} {S : Matrix (Fin (N - l)) (Fin m_v) ℝ}
    {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j) (α : ℝ) :
    (∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ), outputSeq (sys.shiftOutput α) 0 u_z k =
      arxOutputMap (shiftARX arx α) u_z (outputSeq (sys.shiftOutput α) 0 u_z) k) ∧
    (∃ V' ∈ NoiseSet Q S R, ∀ j : Fin (N - l), y (l + j.1) - α • u (l + j.1) =
      arxOutputMap (shiftARX arx α) u (fun t ↦ y t - α • u t) (l + j.1) +
        B_v *ᵥ fun r ↦ V' r j) := by
  obtain ⟨V, hV, hVeq⟩ := hNoisy
  have hout : ∀ (u_z : ℕ → Fin m → ℝ) (t : ℕ),
      outputSeq (sys.shiftOutput α) 0 u_z t = outputSeq sys 0 u_z t - α • u_z t := fun u_z t ↦ by
    have hst : stateSeq (sys.shiftOutput α) 0 u_z t = stateSeq sys 0 u_z t := by
      induction t with
      | zero => simp [stateSeq_zero]
      | succ k ih => simp [stateSeq_succ, ih]
    rw [outputSeq_apply, outputSeq_apply, hst, StateSpaceSystem.shiftOutput_C,
      StateSpaceSystem.shiftOutput_D, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    abel
  refine ⟨fun u_z k ↦ ?_, ⟨V, hV, fun j ↦ by rw [arxOutputMap_shiftARX, hVeq j]; abel⟩⟩
  rw [show outputSeq (sys.shiftOutput α) 0 u_z = fun t ↦ outputSeq sys 0 u_z t - α • u_z t from
    funext (hout u_z), arxOutputMap_shiftARX, ← hArx u_z k]

/-- Output shifting `y_k ↦ y_k - α • u_k` preserves invertibility of `primalNoiseBlock` for every
`α : ℝ` via invertible block row operations. -/
theorem isUnit_primalNoiseBlock_sub_smul {m m_v l N : ℕ} (u y : ℕ → Fin m → ℝ)
    (B_v : Matrix (Fin m) (Fin m_v) ℝ) (Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) (R : Matrix (Fin m_v) (Fin m_v) ℝ) (α : ℝ)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) :
    IsUnit (primalNoiseBlock u (fun k ↦ y k - α • u k) B_v Q S R) := by
  let rowOp (c : ℝ) : Matrix ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ((ExtIdx m l ⊕ Fin m) ⊕ Fin m) ℝ :=
    Matrix.fromBlocks (Matrix.fromBlocks (Matrix.fromBlocks 1 0 (c • 1) 1) 0 0 1) 0
      (Matrix.fromCols 0 (c • 1)) 1
  have hT_unit : IsUnit (rowOp (-α)) := isUnit_of_mul_eq_one (B := rowOp α) (by
    simp only [rowOp, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add]
    rw [← Matrix.fromBlocks_one]; congr 1
    · rw [← Matrix.fromBlocks_one]; congr 1; rw [← Matrix.fromBlocks_one]; congr 1; simp
    · ext i (j | j) <;> simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.mul_apply,
        Fintype.sum_sum_type, Matrix.one_apply, mul_comm])
  have hData : rowOp (-α) * Matrix.fromBlocks (Matrix.fromRows (dataXi u y l N) (dataUXi u l N))
      0 (dataYXi y l N) (1 : Matrix (Fin m) (Fin m) ℝ) =
      Matrix.fromBlocks (Matrix.fromRows (dataXi u (fun k ↦ y k - α • u k) l N) (dataUXi u l N))
        0 (dataYXi (fun k ↦ y k - α • u k) l N) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have hXi : Matrix.fromBlocks (1 : Matrix (Fin l × Fin m) (Fin l × Fin m) ℝ) 0 ((-α) • 1) 1 *
        dataXi u y l N = dataXi u (fun k ↦ y k - α • u k) l N := by
      ext (p | p) j <;> simp [Matrix.fromBlocks, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.one_apply, dataXi_apply, extendedStateVec_l_add_inl, extendedStateVec_l_add_inr,
        sub_eq_add_neg, add_comm]
    dsimp [rowOp]
    rw [Matrix.fromBlocks_multiply, fromBlocks_mul_fromRows, fromCols_mul_fromRows_eq, hXi]
    congr 1; · simp
    · simp
    · ext i j; simp only [Matrix.zero_mul, zero_add, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.smul_apply, dataUXi_apply, dataYXi_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    · simp
  rw [show primalNoiseBlock u (fun k ↦ y k - α • u k) B_v Q S R =
      rowOp (-α) * primalNoiseBlock u y B_v Q S R * (rowOp (-α))ᵀ by
    rw [primalNoiseBlock_def, primalNoiseBlock_def, ← hData]
    simp [Matrix.mul_assoc, Matrix.transpose_mul]]
  exact (hT_unit.mul hUnit).mul (isUnit_transpose_of_isUnit hT_unit)

/-- **Robust Truncated SRG Over-Approximation** (Section IV + Remark 2 at
`sections/results.tex:245-247`): `lim_{τ → ∞} SRG(T^{τ+1})` is contained in the intersection over
`α : ℝ` of the robust data-driven LMI annuli computed from the shifted data
`(u, fun k ↦ y k - α • u k)` with `P ⪰ 0`. -/
theorem setLimit_linearSRG_truncL2Op_subset_robust {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) :
    setLimit (fun τ ↦ linearSRG (truncL2Op sys (τ + 1))) ⊆
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ),
          P.PosSemidef ∧ 0 ≤ τ_mult ∧
            (-robustGainLMI u (fun k ↦ y k - α • u k) B_v Q S R P
              (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef), (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ),
          P.PosSemidef ∧ 0 ≤ τ_mult ∧
            (-robustGainLMI u (fun k ↦ y k - α • u k) B_v Q S R P
              (-((γ : ℝ) ^ 2) • 1) 1 τ_mult).PosSemidef), (γ : ℝ≥0∞)) := by
  rw [setLimit_linearSRG_truncL2Op sys]; refine iInter_mono fun α ↦ ?_
  simp_rw [← truncL2Op_shiftOutput sys _ α]
  obtain ⟨hArx_α, hNoisy_α⟩ := shiftARX_spec sys arx hArx u y B_v hNoisy α
  have hUnit_α := isUnit_primalNoiseBlock_sub_smul u y B_v Q S R α hUnit
  exact srgAnnulus_mono
    (iSup₂_le fun ζ hFeas ↦ robustMinGain_truncL2Op_ge (sys.shiftOutput α) (shiftARX arx α)
      hArx_α u (fun k ↦ y k - α • u k) B_v hQsymm S hRsymm hQneg hNoisy_α hUnit_α hFeas)
    (le_iInf₂ fun γ hFeas ↦ robustMaxGain_truncL2Op_le (sys.shiftOutput α) (shiftARX arx α)
      hArx_α u (fun k ↦ y k - α • u k) B_v hQsymm S hRsymm hQneg hNoisy_α hUnit_α hFeas)

/-- **Robust $\ell_2$ SRG Over-Approximation** (Section IV + Remark 2 at
`sections/results.tex:245-247`): `cl SRG(T)` is contained in the intersection over `α : ℝ` of the
robust data-driven LMI annuli computed from the shifted data `(u, fun k ↦ y k - α • u k)` with
symmetric `P`. -/
theorem closure_linearSRG_l2Op_subset_robust {n m m_v l N : ℕ} (sys : StateSpaceSystem n m)
    (arx : ARXCoefficients m l) (hArx : ∀ (u_z : ℕ → Fin m → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k)
    (u y : ℕ → Fin m → ℝ) (B_v : Matrix (Fin m) (Fin m_v) ℝ)
    {Q : Matrix (Fin (N - l)) (Fin (N - l)) ℝ} (hQsymm : Q.IsSymm)
    (S : Matrix (Fin (N - l)) (Fin m_v) ℝ) {R : Matrix (Fin m_v) (Fin m_v) ℝ} (hRsymm : R.IsSymm)
    (hQneg : (-Q).PosDef) (hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (N - l),
      y (l + j.1) = arxOutputMap arx u y (l + j.1) + B_v *ᵥ fun r ↦ V r j)
    (hUnit : IsUnit (primalNoiseBlock u y B_v Q S R)) :
    closure (linearSRG (l2Op sys)) ⊆
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ),
          P.IsSymm ∧ 0 ≤ τ_mult ∧
            (-robustGainLMI u (fun k ↦ y k - α • u k) B_v Q S R P
              (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef), (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ (P : Matrix (ExtIdx m l) (ExtIdx m l) ℝ) (τ_mult : ℝ),
          P.IsSymm ∧ 0 ≤ τ_mult ∧
            (-robustGainLMI u (fun k ↦ y k - α • u k) B_v Q S R P
              (-((γ : ℝ) ^ 2) • 1) 1 τ_mult).PosSemidef), (γ : ℝ≥0∞)) := by
  rw [closure_linearSRG_l2Op sys]; refine iInter_mono fun α ↦ ?_
  rw [← l2Op_shiftOutput sys α]
  obtain ⟨hArx_α, hNoisy_α⟩ := shiftARX_spec sys arx hArx u y B_v hNoisy α
  have hUnit_α := isUnit_primalNoiseBlock_sub_smul u y B_v Q S R α hUnit
  exact srgAnnulus_mono
    (iSup₂_le fun ζ hFeas ↦ robustMinGain_l2Op_ge (sys.shiftOutput α) (shiftARX arx α)
      hArx_α u (fun k ↦ y k - α • u k) B_v hQsymm S hRsymm hQneg hNoisy_α hUnit_α hFeas)
    (le_iInf₂ fun γ hFeas ↦ robustMaxGain_l2Op_le (sys.shiftOutput α) (shiftARX arx α)
      hArx_α u (fun k ↦ y k - α • u k) B_v hQsymm S hRsymm hQneg hNoisy_α hUnit_α hFeas)

end RobustGainLMIs

/-! ### Section 5: Euclidean Noise-Ball Membership in `NoiseSet` -/

section NoiseBall

/-- Samplewise Euclidean norm bound `∑ i, (V i j)^2 ≤ vBar^2` for all `j : Fin d` implies
`V ∈ NoiseSet (-1) 0 ((vBar^2 * d) • 1)` (Section V, `sections/examples.tex` line 9). -/
theorem noiseBall_mem_noiseSet {m_v d : ℕ} (V : Matrix (Fin m_v) (Fin d) ℝ) (vBar : ℝ)
    (hV : ∀ j : Fin d, ∑ i : Fin m_v, (V i j) ^ 2 ≤ vBar ^ 2) :
    V ∈ NoiseSet (-1 : Matrix (Fin d) (Fin d) ℝ) 0
      ((vBar ^ 2 * (d : ℝ)) • (1 : Matrix (Fin m_v) (Fin m_v) ℝ)) := by
  rw [mem_noiseSet_iff, show (Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ))ᵀ *
      Matrix.fromBlocks (-1 : Matrix (Fin d) (Fin d) ℝ) 0 (0 : Matrix (Fin d) (Fin m_v) ℝ)ᵀ
        ((vBar ^ 2 * (d : ℝ)) • (1 : Matrix (Fin m_v) (Fin m_v) ℝ)) *
      Matrix.fromRows Vᵀ (1 : Matrix (Fin m_v) (Fin m_v) ℝ) =
      -(V * Vᵀ) + (vBar ^ 2 * (d : ℝ)) • (1 : Matrix (Fin m_v) (Fin m_v) ℝ) by
    rw [transpose_fromRows_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows_eq]; simp,
    posSemidef_real_iff']
  refine ⟨by rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one], fun x ↦ ?_⟩
  rw [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    show x ⬝ᵥ ((V * Vᵀ) *ᵥ x) = ∑ j : Fin d, (∑ i : Fin m_v, V i j * x i) ^ 2 by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, mulVec_dotProduct_eq V _ x]
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, sq]]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin d))) ↦
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ V i j) x).trans
      (mul_le_mul_of_nonneg_right (hV j) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dotProduct,
    ← sq] at hsum ⊢; linarith

end NoiseBall

/-! ### Section 6: Minimal Counterexample to Printed Theorem 3 Part 4 with Indefinite `P` -/

section Counterexample

private lemma cex_hIN1 {d : ℕ} (B_v R inner22 : Matrix (Fin 1) (Fin 1) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (S : Matrix (Fin d) (Fin 1) ℝ)
    (hQ : Q = -1) (hS : S = 0) (hBv : B_v = 1) (hR : R = (1 / 32 : ℝ) • 1)
    (h22 : inner22 = (32 : ℝ) • 1) :
    Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) *
      Matrix.fromBlocks (-1) 0 0 inner22 = 1 := by
  subst hQ hS hBv hR h22; rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> simp [smul_smul]

/-- **Counterexample to printed Theorem 3 part 4** (`sections/results.tex:359`,
`arXiv:2603.05239v2`): there exist a minimal 1-state unit-delay system `sys : StateSpaceSystem 1 1`
with lag `1`, difference-operator realization `arx`, trajectory `(u, y)` of length `N = 4`,
symmetric noise parameters `(Q, S, R)` with `(-Q).PosDef`, invertible `primalNoiseBlock`,
symmetric indefinite `P`, `τ_mult ≥ 0`, and `ζ = 1 / 2 > 0` satisfying all hypotheses of
Theorem 3 with `Λ = ζ^2 I` and `Ψ = -I`, yet `minGain (truncL2Op sys (τ + 1)) = 0 < ζ` for every
`τ : ℕ` (while `minGain (l2Op sys) = 1 ≥ ζ`, certifying `robustMinGain_l2Op_ge`). -/
theorem counterexample_robustMinGain_trunc_indefinite :
    ∃ (sys : StateSpaceSystem 1 1) (arx : ARXCoefficients 1 1) (u y : ℕ → Fin 1 → ℝ)
      (B_v : Matrix (Fin 1) (Fin 1) ℝ) (Q : Matrix (Fin (4 - 1)) (Fin (4 - 1)) ℝ)
      (S : Matrix (Fin (4 - 1)) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ)
      (P : Matrix (ExtIdx 1 1) (ExtIdx 1 1) ℝ) (τ_mult : ℝ) (ζ : ℝ≥0),
      sys.IsMinimal ∧ IsLagUpperBound sys.A sys.C 1 ∧
      (∀ (u_z : ℕ → Fin 1 → ℝ) (k : ℕ),
        outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k) ∧
      Q.IsSymm ∧ R.IsSymm ∧ (-Q).PosDef ∧
      (∃ V ∈ NoiseSet Q S R, ∀ j : Fin (4 - 1),
        y (1 + j.1) = arxOutputMap arx u y (1 + j.1) + B_v *ᵥ fun r ↦ V r j) ∧
      IsUnit (primalNoiseBlock u y B_v Q S R) ∧
      P.IsSymm ∧ 0 ≤ τ_mult ∧ (0 : ℝ) < ζ ∧
      (-robustGainLMI u y B_v Q S R P (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef ∧
      (∀ τ : ℕ, minGain (truncL2Op sys (τ + 1)) = 0) ∧
      (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) < (ζ : ℝ≥0∞) ∧
      minGain (l2Op sys) = 1 ∧ (ζ : ℝ≥0∞) ≤ minGain (l2Op sys) := by
  let sys : StateSpaceSystem 1 1 := { A := 0, B := 1, C := 1, D := 0 }
  let arx : ARXCoefficients 1 1 := { coeffA := fun _ ↦ 0, coeffB := fun _ ↦ 1, coeffD := 0 }
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 0 ∨ k = 3 then 1 else 0
  let y : ℕ → Fin 1 → ℝ := outputSeq sys 0 u
  let B_v : Matrix (Fin 1) (Fin 1) ℝ := 1; let Q : Matrix (Fin (4 - 1)) (Fin (4 - 1)) ℝ := -1
  let S : Matrix (Fin (4 - 1)) (Fin 1) ℝ := 0; let R : Matrix (Fin 1) (Fin 1) ℝ := (1 / 32 : ℝ) • 1
  let P : Matrix (ExtIdx 1 1) (ExtIdx 1 1) ℝ :=
    Matrix.fromBlocks ((-1 / 2 : ℝ) • 1) 0 0 ((1 / 4 : ℝ) • 1)
  let τ_mult : ℝ := 1 / 8; let ζ : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hCtrl : Matrix.IsControllable sys.A sys.B := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']; intro z
    rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨fun _ ↦ z, ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      Finset.sum_range_one]; ext i; fin_cases i; simp [sys]
  have hObs : Matrix.IsObservable sys.A sys.C := by
    rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]; intro x hx
    rw [Fintype.card_fin, Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
    simpa [sys] using hx 0 (by decide)
  have hout (u_z : ℕ → Fin 1 → ℝ) (k : ℕ) :
      outputSeq sys 0 u_z k = if 1 ≤ k then u_z (k - 1) else 0 := by
    cases k <;> simp [sys, outputSeq_apply, stateSeq_zero, stateSeq_succ]
  have houtℂ (u_z : ℕ → Fin 1 → ℂ) (k : ℕ) :
      outputSeqℂ sys u_z k = if 1 ≤ k then u_z (k - 1) else 0 := by
    cases k <;> simp [sys, outputSeqℂ_apply, stateSeqℂ_zero, stateSeqℂ_succ]
  have hArx : ∀ (u_z : ℕ → Fin 1 → ℝ) (k : ℕ),
      outputSeq sys 0 u_z k = arxOutputMap arx u_z (outputSeq sys 0 u_z) k := fun u_z k ↦ by
    rw [hout, arxOutputMap_def]; simp only [arx, Matrix.zero_mulVec, zero_add, Fin.sum_univ_one,
      Matrix.one_mulVec, sub_zero, laggedSlice_eq_zeroPadSeq]
    cases k <;>
      [rw [zeroPadSeq_of_neg _ (by omega)]; rw [zeroPadSeq_of_nonneg _ (by omega)]] <;> simp
  have hNoisy : ∃ V ∈ NoiseSet Q S R, ∀ j : Fin (4 - 1),
      y (1 + j.1) = arxOutputMap arx u y (1 + j.1) + B_v *ᵥ fun r ↦ V r j := by
    refine ⟨0, ?_, fun j ↦ by
      change outputSeq sys 0 u (1 + j.1) = arxOutputMap arx u y (1 + j.1) + B_v *ᵥ 0
      rw [hArx u (1 + j.1), Matrix.mulVec_zero, add_zero]⟩
    rw [mem_noiseSet_iff, transpose_fromRows_eq, fromCols_mul_fromBlocks, fromCols_mul_fromRows_eq]
    simp only [Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add,
      Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
    exact ((Matrix.PosDef.one : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef).smul
      (by norm_num : (0 : ℝ) < 1 / 32)).posSemidef
  let Z : Matrix (ExtIdx 1 1 ⊕ Fin 1) (Fin (4 - 1)) ℝ :=
    Matrix.fromRows (dataXi u y 1 4) (dataUXi u 1 4)
  let Y : Matrix (Fin 1) (Fin (4 - 1)) ℝ := dataYXi y 1 4
  have hy_vals : y 0 0 = 0 ∧ y 1 0 = 1 ∧ y 2 0 = 0 ∧ y 3 0 = 0 := by simp only [y, hout]; simp [u]
  have hZ : (∀ j : Fin 3, Z (Sum.inl (Sum.inl (0, 0))) j = if j = 0 then 1 else 0) ∧
      (∀ j : Fin 3, Z (Sum.inl (Sum.inr (0, 0))) j = if j = 1 then 1 else 0) ∧
      (∀ j : Fin 3, Z (Sum.inr 0) j = if j = 2 then 1 else 0) ∧
      (∀ j : Fin 3, Y 0 j = if j = 0 then 1 else 0) :=
    ⟨fun j ↦ by
      simp only [Z, Matrix.fromRows_apply_inl, dataXi_apply, extendedStateVec_l_add_inl]
      fin_cases j <;> simp [u],
     fun j ↦ by
      simp only [Z, Matrix.fromRows_apply_inl, dataXi_apply, extendedStateVec_l_add_inr]
      fin_cases j <;> simp [hy_vals],
     fun j ↦ by fin_cases j <;> simp [Z, dataUXi_apply, u],
     fun j ↦ by fin_cases j <;> simp [Y, dataYXi_apply, hy_vals]⟩
  have hZZT : Z * Zᵀ = 1 := by
    have hidx : ∀ r : ExtIdx 1 1 ⊕ Fin 1,
        r = Sum.inl (Sum.inl (0, 0)) ∨ r = Sum.inl (Sum.inr (0, 0)) ∨ r = Sum.inr 0 := by
      rintro ((⟨i, c⟩ | ⟨i, c⟩) | d) <;>
        [exact (by fin_cases i; fin_cases c; exact Or.inl rfl);
         exact (by fin_cases i; fin_cases c; exact Or.inr (Or.inl rfl));
         exact (by fin_cases d; exact Or.inr (Or.inr rfl))]
    ext r s; rcases hidx r with rfl | rfl | rfl <;> rcases hidx s with rfl | rfl | rfl <;>
      simp [Matrix.mul_apply, hZ.1, hZ.2.1, hZ.2.2.1]
  let dataMat := Matrix.fromBlocks Z 0 Y (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let dataMatInv := Matrix.fromBlocks Zᵀ 0 (-Y * Zᵀ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let innerInv : Matrix (Fin (4 - 1) ⊕ Fin 1) (Fin (4 - 1) ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks (-1) 0 0 ((32 : ℝ) • 1)
  have hPN1 : primalNoiseBlock u y B_v Q S R * (dataMatInvᵀ * innerInv * dataMatInv) = 1 := by
    have hDM1 : dataMat * dataMatInv = 1 := by
      simp [dataMat, dataMatInv, Matrix.fromBlocks_multiply, hZZT, ← Matrix.fromBlocks_one]
    have hDM2 : dataMatInv * dataMat = 1 :=
      (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by decide)).mp hDM1
    rw [primalNoiseBlock_def]
    change (dataMat * Matrix.fromBlocks Q (S * B_vᵀ) (B_v * Sᵀ) (B_v * R * B_vᵀ) * dataMatᵀ) *
      (dataMatInvᵀ * innerInv * dataMatInv) = 1
    exact unit_mul_inv_conj_eq_one hDM1 hDM2
      (cex_hIN1 B_v R ((32 : ℝ) • 1) Q S rfl rfl rfl rfl rfl)
  have hLMI : (-robustGainLMI u y B_v Q S R P (((ζ : ℝ) ^ 2) • 1) (-1) τ_mult).PosSemidef := by
    refine posSemidef_real_iff'.mpr ⟨(robustGainLMI_isSymm u y B_v (by simp [Q, Matrix.IsSymm]) S
      (by simp [R, Matrix.IsSymm]) (by simp [P, Matrix.IsSymm, Matrix.fromBlocks_transpose])
      (by simp [Matrix.IsSymm]) (by simp [Matrix.IsSymm]) τ_mult).neg, fun z ↦ ?_⟩
    let ξ : ExtIdx 1 1 → ℝ := z ∘ Sum.inl ∘ Sum.inl
    let u₀ : Fin 1 → ℝ := z ∘ Sum.inl ∘ Sum.inr; let y₀ : Fin 1 → ℝ := z ∘ Sum.inr
    have hz : z = Sum.elim (Sum.elim ξ u₀) y₀ := by ext ((r | c) | d) <;> rfl
    rw [hz, Matrix.neg_mulVec, dotProduct_neg, quadForm_robustGainLMI_eq]
    let a := ξ (Sum.inl (0, 0)); let b := ξ (Sum.inr (0, 0)); let c := u₀ 0; let d := y₀ 0
    let ξ_next := extShiftA0 1 1 *ᵥ ξ + extShiftB0 1 1 *ᵥ u₀ + extOutputInject 1 1 *ᵥ y₀
    have hξn : ξ_next (Sum.inl (0, 0)) = c ∧ ξ_next (Sum.inr (0, 0)) = d :=
      ⟨by simp [ξ_next, extShiftA0_def, extShiftB0_def, extOutputInject_def, Matrix.mulVec,
         dotProduct, c],
       by simp [ξ_next, extShiftA0_def, extShiftB0_def, extOutputInject_def, Matrix.mulVec,
         dotProduct, d]⟩
    have hPquad : ∀ v : ExtIdx 1 1 → ℝ, v ⬝ᵥ (P *ᵥ v) =
        (-1 / 2 : ℝ) * v (Sum.inl (0, 0)) ^ 2 + (1 / 4 : ℝ) * v (Sum.inr (0, 0)) ^ 2 := fun v ↦ by
      simp only [P, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_one, Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul]; norm_num; ring
    have hu_q : u₀ ⬝ᵥ ((((ζ : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ u₀) =
        (1 / 4 : ℝ) * c ^ 2 := by
      simp only [c, dotProduct, Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul]; rw [show (ζ : ℝ) = 1 / 2 by rfl]; norm_num; ring
    have hy_q : y₀ ⬝ᵥ ((-1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ y₀) = -(d ^ 2) := by
      simp [d, dotProduct, Matrix.neg_mulVec, Matrix.one_mulVec, sq]
    have hDual_q : Sum.elim (Sum.elim ξ u₀) y₀ ⬝ᵥ
        (dualNoiseBlock u y B_v Q S R *ᵥ Sum.elim (Sum.elim ξ u₀) y₀) =
        -(a ^ 2 + b ^ 2 + c ^ 2) + 32 * (d - a) ^ 2 := by
      rw [dualNoiseBlock_def, eq_nonsing_inv_of_mul_eq_one hPN1]
      let z' := Sum.elim (Sum.elim ξ u₀) y₀
      have hv3 : Zᵀ *ᵥ Sum.elim ξ u₀ = ![a, b, c] := by
        ext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
          Fintype.sum_prod_type, hZ.1, hZ.2.1, hZ.2.2.1, a, b, c]
      have hdmi : dataMatInv *ᵥ z' = Sum.elim ![a, b, c] (fun _ ↦ d - a) := by
        dsimp [dataMatInv, z']; rw [fromBlocks_mulVec_sumElim, hv3, Matrix.zero_mulVec, add_zero,
          Matrix.one_mulVec]; congr 1; ext i; fin_cases i
        change ((-Y * Zᵀ) *ᵥ Sum.elim ξ u₀) 0 + y₀ 0 = d - a
        rw [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hv3]
        simp [Matrix.mulVec, dotProduct, hZ.2.2.2, d]; ring
      change z' ⬝ᵥ ((dataMatInvᵀ * innerInv * dataMatInv) *ᵥ z') = _
      rw [show z' ⬝ᵥ ((dataMatInvᵀ * innerInv * dataMatInv) *ᵥ z') =
          (dataMatInv *ᵥ z') ⬝ᵥ (innerInv *ᵥ (dataMatInv *ᵥ z')) by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_comm,
          mulVec_dotProduct_eq dataMatInvᵀ _ z', Matrix.transpose_transpose, dotProduct_comm],
        hdmi, show innerInv = Matrix.fromBlocks (-1) 0 0 ((32 : ℝ) • 1) from rfl,
        fromBlocks_mulVec_sumElim, sumElim_dotProduct_sumElim]
      simp [Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec,
        dotProduct, Fin.sum_univ_three]; ring
    rw [hPquad ξ_next, hξn.1, hξn.2, hPquad ξ, hu_q, hy_q, hDual_q]
    rw [show -(((-1 / 2 : ℝ) * c ^ 2 + 1 / 4 * d ^ 2 - ((-1 / 2) * a ^ 2 + 1 / 4 * b ^ 2) +
        1 / 4 * c ^ 2 + -d ^ 2) - τ_mult * (-(a ^ 2 + b ^ 2 + c ^ 2) + 32 * (d - a) ^ 2)) =
        (1 / 8 : ℝ) * c ^ 2 + (1 / 8 : ℝ) * b ^ 2 +
          (27 / 8 : ℝ) * (a - (32 / 27 : ℝ) * d) ^ 2 + (1 / 108 : ℝ) * d ^ 2 by
      dsimp [τ_mult, a, b]; ring]; positivity
  have htrunc_zero : ∀ τ : ℕ, minGain (truncL2Op sys (τ + 1)) = 0 := fun τ ↦ by
    refine le_antisymm ?_ bot_le
    let g : ℕ → Fin 1 → ℂ := fun k ↦ if k = τ then (fun _ ↦ 1) else 0
    have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin 1, ‖g k i‖ ^ 2) :=
      (by ext k i; split_ifs with hk <;> [rfl; simp [g, show k ≠ τ by omega]] :
        g = fun k ↦ if k < τ + 1 then g k else 0) ▸ summable_trunc_vec (τ := τ + 1) g
    let uℂ : (truncL2Op sys (τ + 1)).domain := ⟨l2SeqOfVec g hg_sum,
      mem_truncatedL2Seqℂ_iff.mpr fun k hk ↦ by ext i; simp [g, show k ≠ τ by omega]⟩
    have hu_norm : ‖(uℂ : L2Seqℂ 1)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← truncIncl_apply 1 (τ + 1) uℂ,
        norm_truncIncl_apply 1 (τ + 1) uℂ, norm_sq_truncatedL2Seq_eq (τ + 1) uℂ,
        Finset.sum_range_succ, Finset.sum_eq_zero fun x hx ↦ by
          simp [uℂ, g, l2SeqToVec_apply, show x ≠ τ from (Finset.mem_range.mp hx).ne], zero_add]
      simp [uℂ, g, l2SeqToVec_apply]
    have hy_norm : ‖truncL2Op sys (τ + 1) uℂ‖ = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, norm_sq_truncL2Op_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < τ + 1 := Finset.mem_range.mp hk; simp only [Fin.sum_univ_one, houtℂ]
      split_ifs with hk1 <;> [simp [uℂ, g, l2SeqToVec_apply, show k - 1 ≠ τ by omega]; simp]
    simpa [hu_norm, hy_norm] using
      minGain_le (show (uℂ : L2Seqℂ 1) ≠ 0 by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero)
  have hl2_isom : ∀ v : (l2Op sys).domain, ‖l2Op sys v‖ = ‖(v : L2Seqℂ 1)‖ := fun v ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_l2Op_apply, norm_sq_l2Seq_eq]
    have hshift : (fun k : ℕ ↦ ∑ i : Fin 1, ‖outputSeqℂ sys (l2SeqToVec (v : L2Seqℂ 1)) k i‖ ^ 2)
        = fun k : ℕ ↦ if 1 ≤ k then ‖(v : L2Seqℂ 1) (k - 1) 0‖ ^ 2 else 0 := by
      ext k; simp only [Fin.sum_univ_one, houtℂ]; split_ifs <;> simp [l2SeqToVec_apply]
    rw [hshift, Summable.tsum_eq_zero_add]
    · simp [l2SeqToVec_apply]
    · rw [← summable_nat_add_iff 1]
      simpa [l2SeqToVec_apply] using summable_l2Seq_norm_sq (v : L2Seqℂ 1)
  have hl2_min : minGain (l2Op sys) = 1 := by
    refine le_antisymm ?_ (le_minGain_iff.mpr fun v hv ↦ by
      rw [hl2_isom v, div_self (norm_ne_zero_iff.mpr hv), ENNReal.ofReal_one])
    obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot (fun hbot ↦
      not_finiteDimensional_l2Op_domain sys (by decide) (by rw [hbot]; infer_instance) :
      (l2Op sys).domain ≠ ⊥)
    have h1 := minGain_le
      (show (u₀ : L2Seqℂ 1) ≠ 0 by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero)
    rwa [hl2_isom u₀, hu₀, div_one, ENNReal.ofReal_one] at h1
  refine ⟨sys, arx, u, y, B_v, Q, S, R, P, τ_mult, ζ,
    (StateSpaceSystem.isMinimal_iff sys).mpr ⟨hCtrl, hObs⟩,
    isLagUpperBound_stateDim (by decide) hObs, hArx, by simp [Q, Matrix.IsSymm],
    by simp [R, Matrix.IsSymm],
    by simpa [Q] using (Matrix.PosDef.one : (1 : Matrix (Fin (4 - 1)) (Fin (4 - 1)) ℝ).PosDef),
    hNoisy, isUnit_of_mul_eq_one hPN1, by simp [P, Matrix.IsSymm, Matrix.fromBlocks_transpose],
    by norm_num [τ_mult], NNReal.coe_pos.mp (by norm_num : (0 : ℝ) < 1 / 2), hLMI, htrunc_zero,
    (by
      simp_rw [htrunc_zero, iInf_const]
      exact ENNReal.coe_pos.mpr (NNReal.coe_pos.mp (by norm_num : (0 : ℝ) < 1 / 2))),
    hl2_min, (by
      rw [hl2_min]
      exact ENNReal.coe_le_one_iff.mpr (NNReal.coe_le_coe.mp (by norm_num : (1 / 2 : ℝ) ≤ 1)))⟩

end Counterexample

end Papers.arxiv_2603_05239
