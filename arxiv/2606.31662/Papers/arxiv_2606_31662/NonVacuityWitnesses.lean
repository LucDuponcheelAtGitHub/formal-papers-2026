module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "Positivity-preserving dynamical low-rank methods for the Vlasov equation",
   arXiv:2606.31662 (v1), https://arxiv.org/abs/2606.31662. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31662.ConservativeCorrectionS
public import Papers.arxiv_2606_31662.PositivityCorrectionKL

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Intended-Domain Non-Vacuity and Feasibility Sharpness Witnesses

Constructs concrete non-degenerate low-rank Vlasov states demonstrating joint satisfiability of the
main theorems and sharpness of the feasibility remarks in Kormann, Nazarov, and Wen
(`arXiv:2606.31662v1`):

1. **Concrete rank-$2$ low-rank Vlasov state on $4 \times 4$ phase space**:
   orthonormal frames $\mathbf{X}, \mathbf{V} \in \mathbb{R}^{4 \times 2}$
   ($\mathbf{X}^\top\mathbf{X} = \mathbf{I}_2$, $\mathbf{V}^\top\mathbf{V} = \mathbf{I}_2$) and
   invertible core $\widetilde{\mathbf{S}} = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$ whose
   uncorrected distribution matrix $\widetilde{\mathbf{F}} = \mathbf{X}\widetilde{\mathbf{S}}
   \mathbf{V}^\top$ exhibits strictly negative entries ($-1/2 < 0$) and momentum drift.
2. **Exact `PP-KL` global minimizer, step transition, and active-set sparsity witness**:
   explicit optimal correction $\delta\mathbf{K}^\star$ satisfying `IsPositivityKLOpt`, verified
   via row-wise `Optimization.IsQPKKT` with at most $r = 2$ active constraints per row, together
   with re-orthonormalized `IsPPKLStep` transition preserving `HasOrthonormalCols` and
   $(\widetilde{\mathbf{K}} + \delta\mathbf{K}^\star)\mathbf{V}^\top \succeq \mathbf{0}$.
3. **Exact `MMC-PP-S` global minimizer and step transition witness**:
   explicit optimal core correction $\delta\mathbf{S}^\star = \begin{pmatrix} 0 & -2 \\ 0 & 0
   \end{pmatrix}$ satisfying `IsMMCPPSOpt`, `IsVectorizedMMCPPSOpt`, and `IsMMCPPSStep`,
   simultaneously enforcing positivity $\mathbf{X}(\widetilde{\mathbf{S}} +
   \delta\mathbf{S}^\star)\mathbf{V}^\top \succeq \mathbf{0}$, discrete mass conservation
   $\mathcal{M}_h = 4$, and discrete momentum conservation $\mathcal{J}_h = 0$.
4. **Rank-$1$ infeasibility sharpness witness (Remark 2 & Section 6)**:
   a rank-$1$ low-rank state with $\mathbf{V} = \frac{1}{\sqrt{2}}(1, -1)^\top$ where positive-mass
   `MMC-PP-S` (`M₀ > 0`) and $\epsilon$-strict positivity ($\epsilon > 0$) admit no feasible
   rank-$1$ correction, justifying basis switching in Algorithm 2 and rank enrichment in
   Algorithm 3.
5. **Counterexample for the sign discrepancy in Eq. (3.7) (`vlasov.tex:368–373`)**:
   an explicit rank-$1$ active subproblem ($\mathbf{A}_{\mathcal{S}} = -\mathbf{V} = (-1)$,
   $\mathbf{y}_{\mathcal{S}} = (-1)$) showing that the un-repaired formula
   $-\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
   \mathbf{y}_{\mathcal{S}}$ violates both active feasibility and KKT stationarity, whereas
   `closedFormPrimal` satisfies full KKT and global optimality.
6. **Continuous 1D1V Vlasov–Poisson conservation non-vacuity witnesses**:
   explicit smooth $L^1$-dominated nonzero phase-space densities witnessing joint satisfiability of
   `hasDerivAt_vlasov_continuousMass` / `vlasov_continuousMass_deriv_eq_zero` and
   `hasDerivAt_vlasov_continuousMomentum` / `vlasov_continuousMomentum_deriv_eq_zero`.

## Main declarations

- `Papers.arxiv_2606_31662.witnessFrameX`, `Papers.arxiv_2606_31662.witnessFrameV`,
  `Papers.arxiv_2606_31662.witnessVelocityGrid`, `Papers.arxiv_2606_31662.witnessCoreS`,
  `Papers.arxiv_2606_31662.witnessFrameX_orthonormal`,
  `Papers.arxiv_2606_31662.witnessFrameV_orthonormal`,
  `Papers.arxiv_2606_31662.witness_uncorrected_has_negative_entry`.
- `Papers.arxiv_2606_31662.witnessOptimalDeltaK`,
  `Papers.arxiv_2606_31662.exists_rank2_ppkl_opt_witness`,
  `Papers.arxiv_2606_31662.exists_rank2_ppkl_step_witness`.
- `Papers.arxiv_2606_31662.witnessOptimalDeltaS`,
  `Papers.arxiv_2606_31662.exists_rank2_mmcpps_opt_witness`,
  `Papers.arxiv_2606_31662.exists_rank2_mmcpps_step_witness`.
- `Papers.arxiv_2606_31662.exists_rank1_infeasible_witness`.
- `Papers.arxiv_2606_31662.cfpd_unrepaired_sign_counterexample`.
- `Papers.arxiv_2606_31662.exists_vlasov_continuousMass_witness`,
  `Papers.arxiv_2606_31662.exists_vlasov_continuousMomentum_witness`.

## Source correspondence

- `vlasov.tex` (`arXiv:2606.31662v1`):
  - Section 2 (Eqs. (2.1)–(2.3)) and Section 4 (Eqs. (4.1)–(4.2), continuous conservation).
  - Section 3 (Eqs. (3.3), (3.4), (3.7), Propositions 3.1–3.2, Algorithm 2, Remark 2).
    In Section 3.2 (`vlasov.tex:368–373`, Eq. (3.7)),
    `cfpd_unrepaired_sign_counterexample` instantiates the sign discrepancy; see
    `README.md#formalization-notes`.
  - Section 4 (Eqs. (4.4)–(4.5), Algorithm 3).
  - Section 6 (feasibility discussion).
-/

public section

namespace Papers.arxiv_2606_31662

open Matrix Set Optimization
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### Concrete Rank-2 Low-Rank Vlasov State on $4 \times 4$ Phase Space -/

section Rank2State

/-- Rank-$2$ spatial orthonormal frame $\mathbf{X} \in \mathbb{R}^{4 \times 2}$ with constant
and oscillatory modes. -/
@[nolint defsWithUnderscore]
noncomputable def witnessFrameX : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if k = 0 then (1 / 2 : ℝ) else if i.val < 2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

lemma witnessFrameX_def : witnessFrameX = Matrix.of fun i k ↦
    if k = 0 then (1 / 2 : ℝ) else if i.val < 2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by rfl

/-- Rank-$2$ velocity orthonormal frame $\mathbf{V} \in \mathbb{R}^{4 \times 2}$ with even and
odd velocity modes. -/
@[nolint defsWithUnderscore]
noncomputable def witnessFrameV : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun j k ↦
    if k = 0 then (1 / 2 : ℝ) else if j.val % 2 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)

lemma witnessFrameV_def : witnessFrameV = Matrix.of fun j k ↦
    if k = 0 then (1 / 2 : ℝ) else if j.val % 2 = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ) := by rfl

/-- Discrete velocity grid $\mathbf{v} = (1, -1, 1, -1)^\top \in \mathbb{R}^4$. -/
@[nolint defsWithUnderscore]
def witnessVelocityGrid : Fin 4 → ℝ :=
  fun j ↦ if j.val % 2 = 0 then (1 : ℝ) else -(1 : ℝ)

lemma witnessVelocityGrid_def :
    witnessVelocityGrid = fun j : Fin 4 ↦ if j.val % 2 = 0 then (1 : ℝ) else -(1 : ℝ) := by
  rfl

/-- Invertible rank-$2$ core matrix $\widetilde{\mathbf{S}} = \begin{pmatrix} 1 & 2 \\ 0 & 1
\end{pmatrix}$ prior to correction. -/
@[nolint defsWithUnderscore]
def witnessCoreS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 2) else (if j = 0 then 0 else 1)

lemma witnessCoreS_def : witnessCoreS = Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then (1 : ℝ) else 2) else (if j = 0 then 0 else 1) := by rfl

/-- Verification that `witnessFrameX` has orthonormal columns ($\mathbf{X}^\top \mathbf{X} =
\mathbf{I}_2$). -/
theorem witnessFrameX_orthonormal : HasOrthonormalCols witnessFrameX := by
  rw [hasOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessFrameX, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Verification that `witnessFrameV` has orthonormal columns ($\mathbf{V}^\top \mathbf{V} =
\mathbf{I}_2$). -/
theorem witnessFrameV_orthonormal : HasOrthonormalCols witnessFrameV := by
  rw [hasOrthonormalCols_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witnessFrameV, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Verification that the uncompressed rank-$2$ distribution $\widetilde{\mathbf{F}} =
\mathbf{X}\widetilde{\mathbf{S}}\mathbf{V}^\top$ contains strictly negative entries
($\widetilde{F}_{0,1} = -1/2 < 0$). -/
theorem witness_uncorrected_has_negative_entry :
    lowRankMatrix witnessFrameX witnessCoreS witnessFrameV 0 1 < 0 := by
  simp [lowRankMatrix_def, witnessFrameX, witnessCoreS, witnessFrameV, Matrix.mul_apply,
    Fin.sum_univ_two]

end Rank2State

/-! ### Exact `PP-KL` Global Minimizer and Active-Set Sparsity Witness -/

section PPKLWitness

/-- Exact optimal $\mathbf{K}$-correction $\delta\mathbf{K}^\star \in \mathbb{R}^{4 \times 2}$
with rows $(1/2, -1/2)$ on rows $0, 1$ and $(0, 0)$ on rows $2, 3$. -/
@[nolint defsWithUnderscore]
noncomputable def witnessOptimalDeltaK : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i k ↦
    if i.val < 2 then (if k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0

lemma witnessOptimalDeltaK_def : witnessOptimalDeltaK = Matrix.of fun i k ↦
    if i.val < 2 then (if k = 0 then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0 := by rfl

/-- KKT Lagrange multipliers $\boldsymbol{\lambda}_i \in \mathbb{R}^4_{\ge 0}$ certifying
row-wise optimality of `witnessOptimalDeltaK` with at most $1 \le r = 2$ active constraints per
row. -/
@[nolint defsWithUnderscore]
def witnessRowMultiplier (i : Fin 4) : Fin 4 → ℝ :=
  fun j ↦ if i.val < 2 ∧ j = 1 then (2 : ℝ) else 0

lemma witnessRowMultiplier_def (i : Fin 4) :
    witnessRowMultiplier i = fun j : Fin 4 ↦ if i.val < 2 ∧ j = 1 then (2 : ℝ) else 0 := by rfl

private lemma witnessRow_isQPKKT (i : Fin 4) :
    IsQPKKT (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 0 (-witnessFrameV)
      ((factorK witnessFrameX witnessCoreS * witnessFrameVᵀ) i)
      (witnessOptimalDeltaK i) (witnessRowMultiplier i) := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [witnessOptimalDeltaK, factorK_def, witnessFrameX, witnessCoreS, witnessFrameV,
        mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · fin_cases i <;> fin_cases j <;> simp [witnessRowMultiplier]
  · fin_cases i <;> fin_cases j <;>
      simp [witnessOptimalDeltaK, factorK_def, witnessFrameX, witnessCoreS, witnessFrameV,
        witnessRowMultiplier, mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  · ext k
    fin_cases i <;> fin_cases k <;>
      simp [witnessOptimalDeltaK, witnessFrameV, witnessRowMultiplier, mulVec, dotProduct,
        Function.swap]

/-- **Non-vacuity witness for `PP-KL` (Section 3, Propositions 3.1–3.2, Algorithm 2)**:
on the non-degenerate rank-$2$ state $(\mathbf{X}, \widetilde{\mathbf{S}}, \mathbf{V})$ whose
uncorrected matrix has negative entries, `witnessOptimalDeltaK` is a global minimizer of
Eq. (3.3), restores entrywise nonnegativity
$(\widetilde{\mathbf{K}} + \delta\mathbf{K}^\star)\mathbf{V}^\top \succeq \mathbf{0}$, and has
at most $1 \le r = 2$ strictly active constraints per row. -/
theorem exists_rank2_ppkl_opt_witness :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 4) (Fin 2) ℝ) (δK : Matrix (Fin 4) (Fin 2) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∃ i j, lowRankMatrix X S_tilde V i j < 0) ∧
      IsPositivityKLOpt (factorK X S_tilde) V δK ∧
      EntrywiseNonneg ((factorK X S_tilde + δK) * Vᵀ) ∧
      ∀ i : Fin 4, ∀ j : Fin 4, 0 < witnessRowMultiplier i j → j = 1 := by
  have hpsd : (2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  refine ⟨witnessFrameX, witnessCoreS, witnessFrameV, witnessOptimalDeltaK,
    witnessFrameX_orthonormal, witnessFrameV_orthonormal,
    ⟨0, 1, witness_uncorrected_has_negative_entry⟩, ?_, ?_, ?_⟩
  · exact (rowSeparability_opt_iff _ _ _).mpr fun i ↦
      isQPPrimalOpt_of_isQPKKT hpsd (witnessRow_isQPKKT i)
  · exact (isPositivityKLFeasible_iff_entrywiseNonneg _ _ _).mp
      (isPositivityKLOpt_iff.mp ((rowSeparability_opt_iff _ _ _).mpr fun i ↦
        isQPPrimalOpt_of_isQPKKT hpsd (witnessRow_isQPKKT i))).1
  · intro i j hj
    simp only [witnessRowMultiplier] at hj
    split_ifs at hj with h
    · exact h.2
    · linarith

/-- **Non-vacuity step witness for `PP-KL` (Algorithm 2)**: on the non-degenerate rank-$2$ state
$(\mathbf{X}, \widetilde{\mathbf{S}}, \mathbf{V})$ whose uncorrected matrix has negative entries,
re-orthonormalizing the corrected factor $\widetilde{\mathbf{K}} + \delta\mathbf{K}^\star =
\mathbf{X}_{\mathrm{next}}\mathbf{S}_{\mathrm{next}}$ yields a valid `IsPPKLStep` transition
satisfying `HasOrthonormalCols X_next`, `HasOrthonormalCols V_next`, and entrywise nonnegativity
of the resulting low-rank distribution. -/
theorem exists_rank2_ppkl_step_witness :
    ∃ (X_tilde : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V_tilde : Matrix (Fin 4) (Fin 2) ℝ)
      (X_next : Matrix (Fin 4) (Fin 2) ℝ) (S_next : Matrix (Fin 2) (Fin 2) ℝ)
      (V_next : Matrix (Fin 4) (Fin 2) ℝ),
      HasOrthonormalCols X_tilde ∧ HasOrthonormalCols V_tilde ∧
      (∃ i j, lowRankMatrix X_tilde S_tilde V_tilde i j < 0) ∧
      IsPPKLStep X_tilde S_tilde V_tilde X_next S_next V_next ∧
      HasOrthonormalCols X_next ∧ HasOrthonormalCols V_next ∧
      EntrywiseNonneg (lowRankMatrix X_next S_next V_next) := by
  let a : ℝ := 1 / Real.sqrt (5 / 2)
  have ha_ne : a ≠ 0 := by positivity
  have ha_sq : a ^ 2 = 2 / 5 := by
    simp only [a, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    norm_num
  let X_next : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun i k ↦
      if k = 0 then (if i.val < 2 then a else a / 2)
      else (if i.val < 2 then a / 2 else -a)
  let S_next : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then a⁻¹ else 0
  have hX_next : HasOrthonormalCols X_next := by
    rw [hasOrthonormalCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X_next, Matrix.mul_apply, Fin.sum_univ_four]
    · linarith [show a * a + a * a + a / 2 * (a / 2) + a / 2 * (a / 2) = 5 / 2 * a ^ 2 by ring]
    · ring
    · ring
    · linarith [show a / 2 * (a / 2) + a / 2 * (a / 2) + -a * -a + -a * -a = 5 / 2 * a ^ 2 by ring]
  have hK_eq : factorK witnessFrameX witnessCoreS + witnessOptimalDeltaK = X_next * S_next := by
    rw [factorK_def]
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [witnessFrameX, witnessCoreS, witnessOptimalDeltaK, X_next, S_next,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [ha_ne] <;> norm_num
  have hfeas : IsPositivityKLFeasible (factorK witnessFrameX witnessCoreS) witnessFrameV
      witnessOptimalDeltaK := by
    rw [isPositivityKLFeasible_iff_entrywiseNonneg, entrywiseNonneg_iff]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [factorK_def, witnessFrameX, witnessCoreS, witnessFrameV, witnessOptimalDeltaK,
        Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hstep : IsPPKLStep witnessFrameX witnessCoreS witnessFrameV X_next S_next witnessFrameV := by
    rw [isPPKLStep_iff]
    exact Or.inl ⟨witnessOptimalDeltaK, hfeas, hK_eq, hX_next, rfl⟩
  obtain ⟨hXn, hVn, hnn⟩ := ppklStep_preserves_positivity_and_orthonormal
    witnessFrameX_orthonormal witnessFrameV_orthonormal hstep
  exact ⟨witnessFrameX, witnessCoreS, witnessFrameV, X_next, S_next, witnessFrameV,
    witnessFrameX_orthonormal, witnessFrameV_orthonormal,
    ⟨0, 1, witness_uncorrected_has_negative_entry⟩, hstep, hXn, hVn, hnn⟩

end PPKLWitness

/-! ### Exact `MMC-PP-S` Global Minimizer Witness -/

section MMCPPSWitness

/-- Exact optimal core correction $\delta\mathbf{S}^\star = \begin{pmatrix} 0 & -2 \\ 0 & 0
\end{pmatrix}$ for `MMC-PP-S` with conserved mass $M_0 = 4$ and momentum $J_0 = 0$. -/
@[nolint defsWithUnderscore]
def witnessOptimalDeltaS : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -(2 : ℝ) else 0

lemma witnessOptimalDeltaS_def : witnessOptimalDeltaS = Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then -(2 : ℝ) else 0 := by rfl

private def witnessMMCPPSMultiplier :
    ((Fin 4 × Fin 4) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit) → ℝ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl ()) => 0
  | Sum.inr (Sum.inr (Sum.inl ())) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => 0

private lemma witnessMMCPPS_isQPKKT :
    IsQPKKT (2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) 0
      (mmcppsIneqMat witnessFrameX witnessFrameV witnessVelocityGrid)
      (mmcppsIneqRhs witnessFrameX witnessCoreS witnessFrameV witnessVelocityGrid 4 0)
      (Matrix.vec witnessOptimalDeltaS) witnessMMCPPSMultiplier := by
  refine ⟨fun idx ↦ ?_, fun idx ↦ ?_, fun idx ↦ ?_, ?_⟩
  · rcases idx with ⟨j, i⟩ | u | u | u | u
    · fin_cases i <;> fin_cases j <;>
        simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerPositivityMat_def, witnessFrameX,
          witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct,
          Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
        norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMassMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct, vecMul,
        Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMassMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessOptimalDeltaS, mulVec, dotProduct, vecMul,
        Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
      norm_num
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS, mulVec, dotProduct,
        vecMul, Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS, mulVec, dotProduct,
        vecMul, Matrix.kroneckerMap, Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
  · rcases idx with _ | u | u | u | u <;> simp [witnessMMCPPSMultiplier]
  · rcases idx with _ | u | u | u | u
    · simp [witnessMMCPPSMultiplier]
    · cases u; simp [witnessMMCPPSMultiplier]
    · cases u; simp [witnessMMCPPSMultiplier]
    · cases u
      simp [mmcppsIneqMat_def, mmcppsIneqRhs_def, kroneckerMomentumMat_def, witnessFrameX,
        witnessCoreS, witnessFrameV, witnessVelocityGrid, witnessOptimalDeltaS,
        witnessMMCPPSMultiplier, mulVec, dotProduct, vecMul, Matrix.kroneckerMap,
        Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two]
    · cases u; simp [witnessMMCPPSMultiplier]
  · ext ⟨c, r⟩
    simp only [Pi.add_apply, Pi.zero_apply, zero_add]
    have h2 : ((2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)) *ᵥ
        Matrix.vec witnessOptimalDeltaS) (c, r) = 2 * witnessOptimalDeltaS r c := by
      rw [smul_mulVec, one_mulVec, Pi.smul_apply, nsmul_eq_mul]
      rfl
    have hmul : ((mmcppsIneqMat witnessFrameX witnessFrameV witnessVelocityGrid)ᵀ *ᵥ
        witnessMMCPPSMultiplier) (c, r) =
        (witnessVelocityGrid ᵥ* witnessFrameV) c *
          ((fun _ : Fin 4 ↦ (1 : ℝ)) ᵥ* witnessFrameX) r := by
      rw [mulVec, dotProduct, Finset.sum_eq_single (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))]
      · rw [Matrix.transpose_apply]
        simp [mmcppsIneqMat_def, kroneckerMomentumMat_def, witnessMMCPPSMultiplier]
      · intro b _ hb
        rcases b with _ | u | u | u | u
        · simp [witnessMMCPPSMultiplier]
        · cases u; simp [witnessMMCPPSMultiplier]
        · cases u; simp [witnessMMCPPSMultiplier]
        · cases u; exact absurd rfl hb
        · cases u; simp [witnessMMCPPSMultiplier]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h2, hmul]
    fin_cases c <;> fin_cases r <;>
      simp [witnessOptimalDeltaS, witnessVelocityGrid, witnessFrameV, witnessFrameX,
        vecMul, dotProduct, Fin.sum_univ_four]
    norm_num

/-- **Non-vacuity witness for `MMC-PP-S` (Section 4, Eqs. (4.4)–(4.5), Algorithm 3)**: on the
non-degenerate rank-$2$ state $(\mathbf{X}, \widetilde{\mathbf{S}}, \mathbf{V})$ whose uncorrected
matrix has negative entries and perturbed momentum $8 \ne 0$, `witnessOptimalDeltaS` is the global
minimizer of both the matrix problem Eq. (4.4) and the Kronecker-product QP Eq. (4.5),
simultaneously restoring entrywise nonnegativity $\mathbf{F} \succeq \mathbf{0}$, discrete mass
$\mathcal{M}_h(\mathbf{F}) = 4$, and discrete momentum $\mathcal{J}_h(\mathbf{F}, \mathbf{v}) = 0$.
-/
theorem exists_rank2_mmcpps_opt_witness :
    ∃ (X : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V : Matrix (Fin 4) (Fin 2) ℝ) (δS : Matrix (Fin 2) (Fin 2) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∃ i j, lowRankMatrix X S_tilde V i j < 0) ∧
      IsMMCPPSOpt X S_tilde V witnessVelocityGrid 4 0 δS ∧
      IsVectorizedMMCPPSOpt X S_tilde V witnessVelocityGrid 4 0 (Matrix.vec δS) ∧
      EntrywiseNonneg (lowRankMatrix X (S_tilde + δS) V) ∧
      discreteMass (lowRankMatrix X (S_tilde + δS) V) = 4 ∧
      discreteMomentum witnessVelocityGrid (lowRankMatrix X (S_tilde + δS) V) = 0 := by
  have hpsd : (2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  have hopt : IsMMCPPSOpt witnessFrameX witnessCoreS witnessFrameV witnessVelocityGrid 4 0
      witnessOptimalDeltaS :=
    (isMMCPPSOpt_iff_isQPPrimalOpt _ _ _ _ _ _ _).mpr
      (isQPPrimalOpt_of_isQPKKT hpsd witnessMMCPPS_isQPKKT)
  obtain ⟨hpos, hmass, hmom⟩ := (isMMCPPSFeasible_iff _ _ _ _ _ _ _).mp (isMMCPPSOpt_iff.mp hopt).1
  exact ⟨witnessFrameX, witnessCoreS, witnessFrameV, witnessOptimalDeltaS,
    witnessFrameX_orthonormal, witnessFrameV_orthonormal,
    ⟨0, 1, witness_uncorrected_has_negative_entry⟩,
    hopt, (mmcpps_equiv_vectorizedQP _ _ _ _ _ _ _).mp hopt, hpos, hmass, hmom⟩

/-- **Non-vacuity step witness for `MMC-PP-S` (Algorithm 3)**: on the non-degenerate rank-$2$
state $(\mathbf{X}, \widetilde{\mathbf{S}}, \mathbf{V})$ whose uncorrected matrix has negative
entries and perturbed momentum $8 \ne 0$, the core update $\mathbf{S}_{\mathrm{next}} =
\widetilde{\mathbf{S}} + \delta\mathbf{S}^\star$ yields a valid `IsMMCPPSStep` transition
preserving column orthonormality, entrywise nonnegativity, discrete mass $\mathcal{M}_h = 4$, and
discrete momentum $\mathcal{J}_h = 0$. -/
theorem exists_rank2_mmcpps_step_witness :
    ∃ (X_tilde : Matrix (Fin 4) (Fin 2) ℝ) (S_tilde : Matrix (Fin 2) (Fin 2) ℝ)
      (V_tilde : Matrix (Fin 4) (Fin 2) ℝ)
      (X_next : Matrix (Fin 4) (Fin 2) ℝ) (S_next : Matrix (Fin 2) (Fin 2) ℝ)
      (V_next : Matrix (Fin 4) (Fin 2) ℝ),
      HasOrthonormalCols X_tilde ∧ HasOrthonormalCols V_tilde ∧
      (∃ i j, lowRankMatrix X_tilde S_tilde V_tilde i j < 0) ∧
      IsMMCPPSStep X_tilde S_tilde V_tilde witnessVelocityGrid 4 0 X_next S_next V_next ∧
      HasOrthonormalCols X_next ∧ HasOrthonormalCols V_next ∧
      EntrywiseNonneg (lowRankMatrix X_next S_next V_next) ∧
      discreteMass (lowRankMatrix X_next S_next V_next) = 4 ∧
      discreteMomentum witnessVelocityGrid (lowRankMatrix X_next S_next V_next) = 0 := by
  obtain ⟨X, S_tilde, V, δS, hX, hV, hneg, _, hvec_opt, _⟩ := exists_rank2_mmcpps_opt_witness
  rw [isVectorizedMMCPPSOpt_iff] at hvec_opt
  have hstep : IsMMCPPSStep X S_tilde V witnessVelocityGrid 4 0 X (S_tilde + δS) V := by
    rw [isMMCPPSStep_iff]
    exact ⟨δS, hvec_opt.1, rfl, rfl, rfl⟩
  obtain ⟨hXn, hVn, hnn, hmass, hmom⟩ :=
    mmcppsStep_preserves_positivity_mass_momentum hX hV hstep
  exact ⟨X, S_tilde, V, X, S_tilde + δS, V, hX, hV, hneg, hstep, hXn, hVn, hnn, hmass, hmom⟩

end MMCPPSWitness

/-! ### Rank-1 Feasibility Sharpness Witness (Remark 2 & Section 6) -/

section FeasibilitySharpness

/-- **Feasibility sharpness witness (Remark 2 & Section 6)**: for a rank-$1$ frame
$\mathbf{V} = \frac{1}{\sqrt{2}}(1, -1)^\top$, any rank-$1$ matrix $\mathbf{F} = \mathbf{K}
\mathbf{V}^\top$ with $\mathbf{F} \succeq \mathbf{0}$ must vanish identically ($\mathbf{F} =
\mathbf{0}$), so neither $\epsilon$-strict positivity ($\epsilon > 0$, Remark 1) nor positive-mass
`MMC-PP-S` ($M_0 > 0$, Section 4) is feasible without switching bases or increasing rank. -/
theorem exists_rank1_infeasible_witness :
    ∃ (X : Matrix (Fin 2) (Fin 1) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧
      (∀ K : Matrix (Fin 2) (Fin 1) ℝ, EntrywiseNonneg (K * Vᵀ) → K * Vᵀ = 0) ∧
      (∀ (S_tilde δS : Matrix (Fin 1) (Fin 1) ℝ) (v : Fin 2 → ℝ) {M₀ J₀ : ℝ},
        0 < M₀ → ¬ IsMMCPPSFeasible X S_tilde V v M₀ J₀ δS) := by
  let c : ℝ := 1 / Real.sqrt 2
  have hc_sq : c ^ 2 = 1 / 2 := by
    simp only [c, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ c
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun j _ ↦ if j = 0 then c else -c
  have hX : HasOrthonormalCols X := by
    rw [hasOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [X, Matrix.mul_apply, of_apply]
    linarith [show c * c + c * c = 2 * c ^ 2 by ring]
  have hV : HasOrthonormalCols V := by
    rw [hasOrthonormalCols_iff]
    ext i j
    fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, of_apply, Fin.sum_univ_two]
    linarith [show c * c + -c * -c = 2 * c ^ 2 by ring]
  have hzero : ∀ K : Matrix (Fin 2) (Fin 1) ℝ, EntrywiseNonneg (K * Vᵀ) → K * Vᵀ = 0 := by
    intro K hnn
    ext i j
    have h0 : 0 ≤ K i 0 * c := by
      simpa [V, Matrix.mul_apply, transpose_apply, of_apply] using (entrywiseNonneg_iff.mp hnn) i 0
    have h1 : K i 0 * c ≤ 0 := by
      have h1' := (entrywiseNonneg_iff.mp hnn) i 1
      simpa [V, Matrix.mul_apply, transpose_apply, of_apply] using h1'
    have hzero_entry : K i 0 * c = 0 := le_antisymm h1 h0
    fin_cases j
    · change (K * Vᵀ) i 0 = 0
      simp [V, Matrix.mul_apply, of_apply, hzero_entry]
    · change (K * Vᵀ) i 1 = 0
      simp [V, Matrix.mul_apply, of_apply, hzero_entry]
  refine ⟨X, V, hX, hV, hzero, ?_⟩
  intro S_tilde δS v M₀ J₀ hM₀ hfeas
  obtain ⟨hpos, hmass, _⟩ := (isMMCPPSFeasible_iff X S_tilde V v M₀ J₀ δS).mp hfeas
  rw [lowRankMatrix_def] at hpos hmass
  have hF0 : X * (S_tilde + δS) * Vᵀ = 0 := hzero (X * (S_tilde + δS)) hpos
  rw [hF0, discreteMass_zero] at hmass
  linarith

end FeasibilitySharpness

/-! ### Counterexample for the Sign Discrepancy in Eq. (3.7) (`vlasov.tex:368–373`) -/

section CFPDErratumCounterexample

/-- **Counterexample for Eq. (3.7) (`vlasov.tex:368–373`, `arXiv:2606.31662v1`)**:
for a rank-$1$ low-rank state $\mathbf{X} = (1)$, $\mathbf{V} = (1)$, $\widetilde{\mathbf{S}} =
(-1)$ on $1 \times 1$ phase space (satisfying $\mathbf{X}^\top\mathbf{X} = \mathbf{I}_1$,
$\mathbf{V}^\top\mathbf{V} = \mathbf{I}_1$, and $\det\widetilde{\mathbf{S}} = -1 \ne 0$), the row
subproblem Eq. (3.4) has $\mathbf{A}_{\mathcal{S}} = -\mathbf{V} = (-1)$ and
$\mathbf{y}_{\mathcal{S}} = (\widetilde{\mathbf{K}}\mathbf{V}^\top)_0 = (-1)$.
With $\boldsymbol{\mu}^\star = -2(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
\mathbf{y}_{\mathcal{S}} = (2) > \mathbf{0}$, the un-repaired expression
$\delta\mathbf{K}_{\mathrm{raw}} = \frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star
= -\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
\mathbf{y}_{\mathcal{S}} = (-1)$ violates active equality
$\mathbf{A}_{\mathcal{S}}\delta\mathbf{K}_{\mathrm{raw}} = \mathbf{y}_{\mathcal{S}}$, primal
feasibility, and KKT stationarity $2\delta\mathbf{K}_{\mathrm{raw}} +
\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = \mathbf{0}$, whereas the repaired step
`closedFormPrimal A_S y_S` $= (1)$ satisfies all KKT and global optimality conditions. -/
theorem cfpd_unrepaired_sign_counterexample :
    ∃ (X : Matrix (Fin 1) (Fin 1) ℝ) (S_tilde : Matrix (Fin 1) (Fin 1) ℝ)
      (V : Matrix (Fin 1) (Fin 1) ℝ),
      HasOrthonormalCols X ∧ HasOrthonormalCols V ∧ IsUnit S_tilde ∧
      let A_S : Matrix (Fin 1) (Fin 1) ℝ := -V
      let y_S : Fin 1 → ℝ := (factorK X S_tilde * Vᵀ) 0
      let muStar : Fin 1 → ℝ := closedFormDual A_S y_S
      let xUnrepaired : Fin 1 → ℝ := (1 / 2 : ℝ) • (A_Sᵀ *ᵥ muStar)
      let xRepaired : Fin 1 → ℝ := closedFormPrimal A_S y_S
      LinearIndependent ℝ A_S ∧
      (0 : ℝ) < muStar 0 ∧
      xUnrepaired = -(A_Sᵀ *ᵥ ((A_S * A_Sᵀ)⁻¹ *ᵥ y_S)) ∧
      (A_S *ᵥ xUnrepaired) 0 ≠ y_S 0 ∧
      ¬ IsQPFeasible A_S y_S xUnrepaired ∧
      (((2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ xUnrepaired + A_Sᵀ *ᵥ muStar : Fin 1 → ℝ) 0) ≠ 0 ∧
      IsQPKKT (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 A_S y_S xRepaired muStar ∧
      IsQPPrimalOpt (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 A_S y_S xRepaired := by
  let X : Matrix (Fin 1) (Fin 1) ℝ := 1
  let S_tilde : Matrix (Fin 1) (Fin 1) ℝ := -1
  let V : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hX : HasOrthonormalCols X := by
    rw [hasOrthonormalCols_def]
    simp [X]
  have hV : HasOrthonormalCols V := by
    rw [hasOrthonormalCols_def]
    simp [V]
  have hS : IsUnit S_tilde := ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩
  refine ⟨X, S_tilde, V, hX, hV, hS, ?_⟩
  dsimp only
  have hA_S : (-V : Matrix (Fin 1) (Fin 1) ℝ) = -1 := rfl
  have hy_S : (factorK X S_tilde * Vᵀ) 0 = fun _ ↦ (-1 : ℝ) := by
    ext j
    fin_cases j
    simp [factorK_def, X, S_tilde, V]
  have hli : LinearIndependent ℝ (-V : Matrix (Fin 1) (Fin 1) ℝ) := by
    change LinearIndependent ℝ (fun i j ↦ (-V : Matrix (Fin 1) (Fin 1) ℝ) i j)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    simp [V] at h0
    intro i
    fin_cases i
    simpa using h0
  have hgram : ((-V : Matrix (Fin 1) (Fin 1) ℝ) * (-V)ᵀ)⁻¹ = 1 := by
    rw [hA_S]
    have hmul : (-1 : Matrix (Fin 1) (Fin 1) ℝ) * (-1)ᵀ = 1 := by simp
    rw [hmul, inv_one]
  have hmu : closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0) = fun _ ↦ (2 : ℝ) := by
    ext i
    fin_cases i
    rw [closedFormDual_def, hgram, hy_S]
    simp
  have hx_unrep_val :
      (1 / 2 : ℝ) • ((-V)ᵀ *ᵥ closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) =
        fun _ ↦ (-1 : ℝ) := by
    ext i
    fin_cases i
    rw [hA_S, hmu]
    simp [mulVec, dotProduct]
  have hx_unrep_eq :
      (1 / 2 : ℝ) • ((-V)ᵀ *ᵥ closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) =
        -((-V)ᵀ *ᵥ ((-V * (-V)ᵀ)⁻¹ *ᵥ (factorK X S_tilde * Vᵀ) 0)) := by
    rw [hx_unrep_val, hA_S, hgram, hy_S]
    ext i
    fin_cases i
    simp [mulVec, dotProduct]
  have hrep_val : closedFormPrimal (-V) ((factorK X S_tilde * Vᵀ) 0) = fun _ ↦ (1 : ℝ) := by
    ext i
    fin_cases i
    rw [closedFormPrimal_def, hA_S, hmu]
    simp [mulVec, dotProduct]
  have hkkt :
      IsQPKKT (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (-V) ((factorK X S_tilde * Vᵀ) 0)
        (closedFormPrimal (-V) ((factorK X S_tilde * Vᵀ) 0))
        (closedFormDual (-V) ((factorK X S_tilde * Vᵀ) 0)) := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · fin_cases j
      rw [hA_S, hrep_val, hy_S]
      simp [mulVec, dotProduct]
    · fin_cases j
      rw [hmu]
      norm_num
    · fin_cases j
      rw [hA_S, hrep_val, hy_S]
      simp [mulVec, dotProduct]
    · ext k
      fin_cases k
      rw [hA_S, hrep_val, hmu]
      simp [mulVec, dotProduct]
  have hpsd : (2 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  refine ⟨hli, ?_, hx_unrep_eq, ?_, ?_, ?_, hkkt, isQPPrimalOpt_of_isQPKKT hpsd hkkt⟩
  · rw [hmu]
    norm_num
  · rw [hA_S, hx_unrep_val, hy_S]
    simp [mulVec, dotProduct]
    norm_num
  · intro hfeas
    have h0 := hfeas 0
    rw [hA_S, hx_unrep_val, hy_S] at h0
    simp [mulVec, dotProduct] at h0
    linarith
  · rw [hA_S, hx_unrep_val, hmu]
    simp [mulVec, dotProduct]

end CFPDErratumCounterexample

/-! ### Continuous 1D1V Vlasov–Poisson Conservation Non-Vacuity Witnesses -/

section ContinuousConservationWitnesses

open Filter Topology MeasureTheory

private lemma half_exp_neg_sq_integrable :
    Integrable (fun y : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * y ^ 2)) volume := by
  simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma abs_pow_mul_exp_neg_half_le (k : ℕ) (y : ℝ) :
    |y| ^ k * Real.exp (-(1 / 2 : ℝ) * y ^ 2) ≤ 1 + (2 : ℝ) ^ k * k.factorial := by
  have h1 : |y| ^ k ≤ 1 + |y| ^ (2 * k) := by
    by_cases hy : |y| ≤ 1
    · have : |y| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg y) hy
      linarith [pow_nonneg (abs_nonneg y) (2 * k)]
    · push Not at hy
      have : |y| ^ k ≤ |y| ^ (2 * k) := pow_le_pow_right₀ hy.le (by omega)
      linarith
  have h2 : |y| ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) ≤ (2 : ℝ) ^ k * k.factorial := by
    have hpow := Real.pow_div_factorial_le_exp (y ^ 2 / 2) (by positivity) k
    have hexp_pos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
    have hsq : |y| ^ (2 * k) = (y ^ 2) ^ k := by rw [pow_mul, sq_abs]
    have hneg : Real.exp (-(1 / 2 : ℝ) * y ^ 2) = (Real.exp (y ^ 2 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hsq, hneg]
    have hle : (y ^ 2) ^ k ≤ ((2 : ℝ) ^ k * k.factorial) * Real.exp (y ^ 2 / 2) := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)] at hpow
      nlinarith
    exact (mul_inv_le_iff₀ hexp_pos).mpr
      (by simpa [mul_comm, mul_assoc, mul_left_comm] using hle)
  have hexp_le1 : Real.exp (-(1 / 2 : ℝ) * y ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  calc |y| ^ k * Real.exp (-(1 / 2 : ℝ) * y ^ 2)
      ≤ (1 + |y| ^ (2 * k)) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp (-(1 / 2 : ℝ) * y ^ 2) +
          |y| ^ (2 * k) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by ring
    _ ≤ 1 + (2 : ℝ) ^ k * k.factorial := add_le_add hexp_le1 h2

private lemma abs_pow_mul_exp_neg_sq_le (k : ℕ) (y : ℝ) :
    |y| ^ k * Real.exp (-y ^ 2) ≤
      (1 + (2 : ℝ) ^ k * k.factorial) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
  have hsplit : Real.exp (-y ^ 2) =
      Real.exp (-(1 / 2 : ℝ) * y ^ 2) * Real.exp (-(1 / 2 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_pow_mul_exp_neg_half_le k y) (Real.exp_pos _).le

private lemma abs_pow_mul_exp_neg_sq_tendsto (k : ℕ) :
    Tendsto (fun y : ℝ ↦ |y| ^ k * Real.exp (-y ^ 2)) atBot (𝓝 0) ∧
    Tendsto (fun y : ℝ ↦ |y| ^ k * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have hbot : Tendsto (fun y : ℝ ↦
      (1 + (2 : ℝ) ^ k * k.factorial) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atBot (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ 2) atBot atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop).congr
          fun y ↦ by simp)
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (1 + (2 : ℝ) ^ k * k.factorial)
  have htop : Tendsto (fun y : ℝ ↦
      (1 + (2 : ℝ) ^ k * k.factorial) * Real.exp (-(1 / 2 : ℝ) * y ^ 2)) atTop (𝓝 0) := by
    have ht : Tendsto (fun y : ℝ ↦ -(1 / 2 : ℝ) * y ^ 2) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using (Real.tendsto_exp_atBot.comp ht).const_mul (1 + (2 : ℝ) ^ k * k.factorial)
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbot
      (fun y ↦ mul_nonneg (pow_nonneg (abs_nonneg y) k) (Real.exp_pos _).le)
      (abs_pow_mul_exp_neg_sq_le k),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun y ↦ mul_nonneg (pow_nonneg (abs_nonneg y) k) (Real.exp_pos _).le)
      (abs_pow_mul_exp_neg_sq_le k)⟩

private lemma abs_pow_mul_exp_neg_sq_integrable (k : ℕ) :
    Integrable (fun y : ℝ ↦ |y| ^ k * Real.exp (-y ^ 2)) volume :=
  (half_exp_neg_sq_integrable.const_mul (1 + (2 : ℝ) ^ k * k.factorial)).mono'
    ((continuous_abs.pow k).mul
      (Real.continuous_exp.comp (continuous_pow 2).neg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg y) k) (Real.exp_pos _).le)]
      exact abs_pow_mul_exp_neg_sq_le k y)

private lemma integrable_of_bound_abs_pow_exp (C : ℝ) (kx kv : ℕ) (φ : ℝ × ℝ → ℝ)
    (hcont : Continuous φ)
    (hle : ∀ p : ℝ × ℝ, ‖φ p‖ ≤
      C * ((|p.1| ^ kx + 1) * Real.exp (-p.1 ^ 2)) *
        ((|p.2| ^ kv + 1) * Real.exp (-p.2 ^ 2))) :
    Integrable φ volume := by
  have hint1 : Integrable (fun x : ℝ ↦ (|x| ^ kx + 1) * Real.exp (-x ^ 2)) volume := by
    have heq : (fun x : ℝ ↦ (|x| ^ kx + 1) * Real.exp (-x ^ 2)) =
        fun x ↦ |x| ^ kx * Real.exp (-x ^ 2) + |x| ^ 0 * Real.exp (-x ^ 2) := by
      ext x
      simp
      ring
    rw [heq]
    exact (abs_pow_mul_exp_neg_sq_integrable kx).add (abs_pow_mul_exp_neg_sq_integrable 0)
  have hint2 : Integrable (fun v : ℝ ↦ (|v| ^ kv + 1) * Real.exp (-v ^ 2)) volume := by
    have heq : (fun v : ℝ ↦ (|v| ^ kv + 1) * Real.exp (-v ^ 2)) =
        fun v ↦ |v| ^ kv * Real.exp (-v ^ 2) + |v| ^ 0 * Real.exp (-v ^ 2) := by
      ext v
      simp
      ring
    rw [heq]
    exact (abs_pow_mul_exp_neg_sq_integrable kv).add (abs_pow_mul_exp_neg_sq_integrable 0)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      C * (((|p.1| ^ kx + 1) * Real.exp (-p.1 ^ 2)) *
        ((|p.2| ^ kv + 1) * Real.exp (-p.2 ^ 2)))) volume := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    exact (hint1.mul_prod hint2).const_mul C
  exact hint_prod.mono' hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p ↦ by simpa [mul_assoc] using hle p)

private lemma integrable_1d_of_bound_abs_pow_exp (C : ℝ) (k : ℕ) (φ : ℝ → ℝ)
    (hcont : Continuous φ)
    (hle : ∀ y : ℝ, ‖φ y‖ ≤ C * ((|y| ^ k + 1) * Real.exp (-y ^ 2))) :
    Integrable φ volume := by
  have hint1 : Integrable (fun y : ℝ ↦ (|y| ^ k + 1) * Real.exp (-y ^ 2)) volume := by
    have heq : (fun y : ℝ ↦ (|y| ^ k + 1) * Real.exp (-y ^ 2)) =
        fun y ↦ |y| ^ k * Real.exp (-y ^ 2) + |y| ^ 0 * Real.exp (-y ^ 2) := by
      ext y
      simp
      ring
    rw [heq]
    exact (abs_pow_mul_exp_neg_sq_integrable k).add (abs_pow_mul_exp_neg_sq_integrable 0)
  exact (hint1.const_mul C).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hle)

/-- **Non-vacuity witness for 1D1V continuous Vlasov mass conservation (`LowRankVlasov.lean`)**:
an explicit nonzero smooth Gaussian density linearized along free transport satisfies every
regularity, domination, $L^1$-integrability, far-field decay, and Vlasov PDE hypothesis of
`hasDerivAt_vlasov_continuousMass` and `vlasov_continuousMass_deriv_eq_zero`. -/
theorem exists_vlasov_continuousMass_witness :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t δ : ℝ),
      0 < δ ∧
      (∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s) ∧
      (∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
      (∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v) ∧
      (∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
        E t x * deriv (fun u ↦ f t x u) v = 0) ∧
      (∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ f s p.1 p.2) volume) ∧
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) t) volume ∧
      (∃ bound : ℝ × ℝ → ℝ, Integrable bound volume ∧
        ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
          ‖deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun y ↦ f t y p.2) p.1) volume ∧
      Integrable (fun p : ℝ × ℝ ↦ E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) volume ∧
      (∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume) ∧
      (∀ x, Integrable (fun v ↦ deriv (fun u ↦ f t x u) v) volume) ∧
      (∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧ Tendsto (fun x ↦ f t x v) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun v ↦ f t x v) atBot (𝓝 0) ∧ Tendsto (fun v ↦ f t x v) atTop (𝓝 0)) ∧
      f t 0 0 ≠ 0 ∧
      deriv (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, f s x v) t = 0 := by
  let g : ℝ → ℝ → ℝ := fun x v ↦ Real.exp (-x ^ 2) * Real.exp (-v ^ 2)
  let gx : ℝ → ℝ → ℝ := fun x v ↦ (-2 * x * Real.exp (-x ^ 2)) * Real.exp (-v ^ 2)
  let gv : ℝ → ℝ → ℝ := fun x v ↦ Real.exp (-x ^ 2) * (-2 * v * Real.exp (-v ^ 2))
  let h : ℝ → ℝ → ℝ := fun x v ↦ -(v * gx x v)
  let f : ℝ → ℝ → ℝ → ℝ := fun s x v ↦ g x v + s * h x v
  let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hgx_eq : ∀ x v, HasDerivAt (fun y ↦ g y v) (gx x v) x := fun x v ↦ by
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * (-2 * x)) x :=
      (((hasDerivAt_pow 2 x).neg).exp).congr_deriv (by simp)
    exact (he.mul_const (Real.exp (-v ^ 2))).congr_deriv (by simp only [gx]; ring)
  have hgv_eq : ∀ x v, HasDerivAt (fun u ↦ g x u) (gv x v) v := fun x v ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
        (-2 * v * Real.exp (-v ^ 2)) v :=
      (((hasDerivAt_pow 2 v).neg).exp).congr_deriv (by simp; ring)
    exact (he.const_mul (Real.exp (-x ^ 2))).congr_deriv (by simp only [gv])
  have hft_hasDeriv : ∀ s x v, HasDerivAt (fun r ↦ f r x v) (h x v) s := fun s x v ↦
    (((hasDerivAt_id s).mul_const (h x v)).const_add (g x v)).congr_deriv (by ring)
  have hft_diff : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s :=
    fun s _ x v ↦ (hft_hasDeriv s x v).differentiableAt
  have hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f 0 y v) x := fun x v ↦ by
    have h0 : (fun y ↦ f 0 y v) = fun y ↦ g y v := funext fun y ↦ by simp [f]
    rw [h0]
    exact (hgx_eq x v).differentiableAt
  have hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f 0 x u) v := fun x v ↦ by
    have h0 : (fun u ↦ f 0 x u) = fun u ↦ g x u := funext fun u ↦ by simp [f]
    rw [h0]
    exact (hgv_eq x v).differentiableAt
  have hdx_val : ∀ x v, deriv (fun y ↦ f 0 y v) x = gx x v := fun x v ↦ by
    have h0 : (fun y ↦ f 0 y v) = fun y ↦ g y v := funext fun y ↦ by simp [f]
    rw [h0]
    exact (hgx_eq x v).deriv
  have hdv_val : ∀ x v, deriv (fun u ↦ f 0 x u) v = gv x v := fun x v ↦ by
    have h0 : (fun u ↦ f 0 x u) = fun u ↦ g x u := funext fun u ↦ by simp [f]
    rw [h0]
    exact (hgv_eq x v).deriv
  have hvlasov : ∀ x v, deriv (fun r ↦ f r x v) 0 + v * deriv (fun y ↦ f 0 y v) x +
      E 0 x * deriv (fun u ↦ f 0 x u) v = 0 := fun x v ↦ by
    rw [(hft_hasDeriv 0 x v).deriv, hdx_val]
    simp only [h, E, zero_mul, add_zero]
    ring
  have hcont_g : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)).mul
      (Real.continuous_exp.comp ((continuous_snd.pow 2).neg))
  have hcont_gx : Continuous (fun p : ℝ × ℝ ↦ gx p.1 p.2) :=
    ((continuous_const.mul continuous_fst).mul
      (Real.continuous_exp.comp ((continuous_fst.pow 2).neg))).mul
      (Real.continuous_exp.comp ((continuous_snd.pow 2).neg))
  have hcont_h : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2) :=
    (continuous_snd.mul hcont_gx).neg
  have hpow1_id : ∀ y : ℝ, |y| ≤ |y| ^ 1 + 1 := fun y ↦ by simp
  have hf_int : ∀ s : ℝ, Integrable (fun p : ℝ × ℝ ↦ f s p.1 p.2) volume := fun s ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ f s p.1 p.2) :=
      hcont_g.add (continuous_const.mul hcont_h)
    refine integrable_of_bound_abs_pow_exp (1 + 2 * |s|) 1 1 _ hcont fun p ↦ ?_
    have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
    have hx0 : (1 : ℝ) ≤ (|p.1| ^ 1 + 1) := by linarith [pow_nonneg (abs_nonneg p.1) 1]
    have hv0 : (1 : ℝ) ≤ (|p.2| ^ 1 + 1) := by linarith [pow_nonneg (abs_nonneg p.2) 1]
    have hx1 : |p.1| ≤ |p.1| ^ 1 + 1 := hpow1_id p.1
    have hv1 : |p.2| ≤ |p.2| ^ 1 + 1 := hpow1_id p.2
    rw [Real.norm_eq_abs]
    have hfeq : f s p.1 p.2 =
        (1 + s * (2 * p.1 * p.2)) * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by
      simp only [f, g, h, gx]
      ring
    rw [hfeq, abs_mul, abs_mul, abs_of_nonneg hexpx, abs_of_nonneg hexpv]
    have hcoef : |1 + s * (2 * p.1 * p.2)| ≤
        (1 + 2 * |s|) * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) := by
      calc |1 + s * (2 * p.1 * p.2)|
          ≤ 1 + |s * (2 * p.1 * p.2)| := by simpa using abs_add_le (1 : ℝ) (s * (2 * p.1 * p.2))
        _ = 1 + 2 * |s| * |p.1| * |p.2| := by simp [abs_mul]; ring
        _ ≤ 1 * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) +
              2 * |s| * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) := by
            have h1 : (1 : ℝ) ≤ (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) := by nlinarith [hx0, hv0]
            have h2 : |p.1| * |p.2| ≤ (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) :=
              mul_le_mul hx1 hv1 (abs_nonneg _) (by linarith [abs_nonneg p.1])
            nlinarith [abs_nonneg s]
        _ = (1 + 2 * |s|) * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) := by ring
    calc |1 + s * (2 * p.1 * p.2)| * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)
        ≤ ((1 + 2 * |s|) * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1)) *
            Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by gcongr
      _ = (1 + 2 * |s|) * ((|p.1| ^ 1 + 1) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hdt_eq : (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) 0) = fun p ↦ h p.1 p.2 :=
    funext fun p ↦ (hft_hasDeriv 0 p.1 p.2).deriv
  have hdt_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) 0) := by
    rw [hdt_eq]
    exact hcont_h
  have hbound_int : Integrable (fun p : ℝ × ℝ ↦
      2 * ((|p.1| ^ 1 + 1) * Real.exp (-p.1 ^ 2)) *
        ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2))) volume := by
    refine integrable_of_bound_abs_pow_exp 2 1 1 _ (by fun_prop) fun p ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hbound : ∀ᵐ (p : ℝ × ℝ) ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖deriv (fun r ↦ f r p.1 p.2) s‖ ≤
        2 * ((|p.1| ^ 1 + 1) * Real.exp (-p.1 ^ 2)) *
          ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2)) :=
    Filter.Eventually.of_forall fun (p : ℝ × ℝ) s _ ↦ by
      rw [(hft_hasDeriv s p.1 p.2).deriv, Real.norm_eq_abs]
      have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
      have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
      have hx1 : |p.1| ≤ |p.1| ^ 1 + 1 := hpow1_id p.1
      have hv1 : |p.2| ≤ |p.2| ^ 1 + 1 := hpow1_id p.2
      rw [show h p.1 p.2 = 2 * p.1 * p.2 * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) by
          simp only [h, gx]; ring,
        abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_nonneg hexpx, abs_of_nonneg hexpv]
      calc 2 * |p.1| * |p.2| * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)
          ≤ 2 * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) *
              Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by gcongr
        _ = 2 * ((|p.1| ^ 1 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hvx_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun y ↦ f 0 y p.2) p.1) volume := by
    have heq : (fun p : ℝ × ℝ ↦ p.2 * deriv (fun y ↦ f 0 y p.2) p.1) =
        fun p ↦ p.2 * gx p.1 p.2 := funext fun p ↦ by rw [hdx_val]
    rw [heq]
    refine integrable_of_bound_abs_pow_exp 2 1 1 _ (continuous_snd.mul hcont_gx) fun p ↦ ?_
    have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
    have hx1 : |p.1| ≤ |p.1| ^ 1 + 1 := hpow1_id p.1
    have hv1 : |p.2| ≤ |p.2| ^ 1 + 1 := hpow1_id p.2
    rw [Real.norm_eq_abs, show p.2 * gx p.1 p.2 =
        (-2 * p.1) * p.2 * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) by simp only [gx]; ring,
      abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hexpx, abs_of_nonneg hexpv]
    calc 2 * |p.1| * |p.2| * Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2)
        ≤ 2 * (|p.1| ^ 1 + 1) * (|p.2| ^ 1 + 1) *
            Real.exp (-p.1 ^ 2) * Real.exp (-p.2 ^ 2) := by gcongr
      _ = 2 * ((|p.1| ^ 1 + 1) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hEv_int : Integrable (fun p : ℝ × ℝ ↦
      E 0 p.1 * deriv (fun u ↦ f 0 p.1 u) p.2) volume := by
    simp only [E, zero_mul]
    exact integrable_zero _ _ _
  have hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f 0 y v) x) volume := fun v ↦ by
    have heq : (fun x ↦ deriv (fun y ↦ f 0 y v) x) = fun x ↦ gx x v :=
      funext fun x ↦ hdx_val x v
    rw [heq]
    have hcont : Continuous (fun x ↦ gx x v) :=
      ((continuous_const.mul continuous_id).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg))).mul continuous_const
    refine integrable_1d_of_bound_abs_pow_exp (2 * Real.exp (-v ^ 2)) 1 _ hcont fun x ↦ ?_
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hx1 : |x| ≤ |x| ^ 1 + 1 := hpow1_id x
    rw [Real.norm_eq_abs, show gx x v = (-2 * x * Real.exp (-x ^ 2)) * Real.exp (-v ^ 2) from rfl,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hexpx, abs_of_nonneg hexpv]
    calc 2 * |x| * Real.exp (-x ^ 2) * Real.exp (-v ^ 2)
        ≤ 2 * (|x| ^ 1 + 1) * Real.exp (-x ^ 2) * Real.exp (-v ^ 2) := by gcongr
      _ = 2 * Real.exp (-v ^ 2) * ((|x| ^ 1 + 1) * Real.exp (-x ^ 2)) := by ring
  have hdv_int : ∀ x, Integrable (fun v ↦ deriv (fun u ↦ f 0 x u) v) volume := fun x ↦ by
    have heq : (fun v ↦ deriv (fun u ↦ f 0 x u) v) = fun v ↦ gv x v :=
      funext fun v ↦ hdv_val x v
    rw [heq]
    have hcont : Continuous (fun v ↦ gv x v) :=
      continuous_const.mul
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg)))
    refine integrable_1d_of_bound_abs_pow_exp (2 * Real.exp (-x ^ 2)) 1 _ hcont fun v ↦ ?_
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hv1 : |v| ≤ |v| ^ 1 + 1 := hpow1_id v
    rw [Real.norm_eq_abs, show gv x v = Real.exp (-x ^ 2) * (-2 * v * Real.exp (-v ^ 2)) from rfl,
      abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg hexpx, abs_of_nonneg hexpv]
    calc Real.exp (-x ^ 2) * (2 * |v| * Real.exp (-v ^ 2))
        ≤ Real.exp (-x ^ 2) * (2 * (|v| ^ 1 + 1) * Real.exp (-v ^ 2)) := by gcongr
      _ = 2 * Real.exp (-x ^ 2) * ((|v| ^ 1 + 1) * Real.exp (-v ^ 2)) := by ring
  have hdecay_x : ∀ v, Tendsto (fun x ↦ f 0 x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f 0 x v) atTop (𝓝 0) := fun v ↦ by
    have ht0 := abs_pow_mul_exp_neg_sq_tendsto 0
    have heq : (fun x ↦ f 0 x v) = fun x ↦ Real.exp (-v ^ 2) * Real.exp (-x ^ 2) := by
      ext x
      simp only [f, g]
      ring
    rw [heq]
    exact ⟨by simpa using ht0.1.const_mul (Real.exp (-v ^ 2)),
      by simpa using ht0.2.const_mul (Real.exp (-v ^ 2))⟩
  have hdecay_v : ∀ x, Tendsto (fun v ↦ f 0 x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ f 0 x v) atTop (𝓝 0) := fun x ↦ by
    have ht0 := abs_pow_mul_exp_neg_sq_tendsto 0
    have heq : (fun v ↦ f 0 x v) = fun v ↦ Real.exp (-x ^ 2) * Real.exp (-v ^ 2) := by
      ext v
      simp only [f, g]
      ring
    rw [heq]
    exact ⟨by simpa using ht0.1.const_mul (Real.exp (-x ^ 2)),
      by simpa using ht0.2.const_mul (Real.exp (-x ^ 2))⟩
  have hf_nz : f 0 0 0 ≠ 0 := by
    simp only [f, g]
    norm_num
  have hmass := vlasov_continuousMass_deriv_eq_zero (one_pos : (0 : ℝ) < 1)
    hft_diff hfx_diff hfv_diff hvlasov (Filter.Eventually.of_forall hf_int)
    hdt_cont.aestronglyMeasurable hbound_int hbound hvx_int hEv_int hdx_int hdv_int
    hdecay_x hdecay_v
  exact ⟨f, E, 0, 1, one_pos, hft_diff, hfx_diff, hfv_diff, hvlasov,
    Filter.Eventually.of_forall hf_int, hdt_cont.aestronglyMeasurable, ⟨_, hbound_int, hbound⟩,
    hvx_int, hEv_int, hdx_int, hdv_int, hdecay_x, hdecay_v, hf_nz, hmass⟩

/-- **Non-vacuity witness for 1D1V continuous Vlasov–Poisson momentum conservation
(`LowRankVlasov.lean`)**: an explicit nonzero smooth Gaussian–Poisson density paired with
potential $\Phi(t, x) = e^{-x^2}$, electric field $E(t, x) = 2x e^{-x^2}$, and charge density
$\rho(t, x) = (2 - 4x^2) e^{-x^2}$ satisfies $-\partial_x^2 \Phi = \rho = \int f\,dv$ and every
regularity, domination, $L^1$-integrability, far-field decay, and Vlasov PDE hypothesis of
`hasDerivAt_vlasov_continuousMomentum` and `vlasov_continuousMomentum_deriv_eq_zero`. -/
theorem exists_vlasov_continuousMomentum_witness :
    ∃ (f : ℝ → ℝ → ℝ → ℝ) (Φ E ρ : ℝ → ℝ → ℝ) (t δ : ℝ),
      0 < δ ∧
      (∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s) ∧
      (∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x) ∧
      (∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v) ∧
      (∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
        E t x * deriv (fun u ↦ f t x u) v = 0) ∧
      (∀ x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ Φ t z) y) x) ∧
      (∀ x, E t x = -deriv (fun y ↦ Φ t y) x) ∧
      (∀ x, -deriv (fun y ↦ deriv (fun z ↦ Φ t z) y) x = ρ t x) ∧
      (∀ x, ρ t x = ∫ v : ℝ, f t x v) ∧
      (∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) volume) ∧
      AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) t) volume ∧
      (∃ bound : ℝ × ℝ → ℝ, Integrable bound volume ∧
        ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
          ‖p.2 * deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p) ∧
      Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) volume ∧
      Integrable (fun p : ℝ × ℝ ↦ E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2)) volume ∧
      (∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume) ∧
      (∀ x, Integrable (fun v ↦ f t x v) volume) ∧
      (∀ x, Integrable (fun v ↦ v * deriv (fun u ↦ f t x u) v) volume) ∧
      Integrable (fun x ↦ ρ t x * E t x) volume ∧
      (∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧ Tendsto (fun x ↦ f t x v) atTop (𝓝 0)) ∧
      (∀ x, Tendsto (fun v ↦ v * f t x v) atBot (𝓝 0) ∧
        Tendsto (fun v ↦ v * f t x v) atTop (𝓝 0)) ∧
      (∃ c_bot c_top : ℝ, c_top ^ 2 = c_bot ^ 2 ∧
        Tendsto (fun x ↦ E t x) atBot (𝓝 c_bot) ∧
        Tendsto (fun x ↦ E t x) atTop (𝓝 c_top)) ∧
      f t 0 0 ≠ 0 ∧
      deriv (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v) t = 0 := by
  let Φ : ℝ → ℝ → ℝ := fun _ x ↦ Real.exp (-x ^ 2)
  let E : ℝ → ℝ → ℝ := fun _ x ↦ 2 * x * Real.exp (-x ^ 2)
  let ρ : ℝ → ℝ → ℝ := fun _ x ↦ (2 - 4 * x ^ 2) * Real.exp (-x ^ 2)
  let c : ℝ := 1 / Real.sqrt Real.pi
  let g : ℝ → ℝ → ℝ := fun x v ↦ c * Real.exp (-v ^ 2) * ρ 0 x
  let gx : ℝ → ℝ → ℝ :=
    fun x v ↦ c * Real.exp (-v ^ 2) * ((8 * x ^ 3 - 12 * x) * Real.exp (-x ^ 2))
  let gv : ℝ → ℝ → ℝ := fun x v ↦ c * (-2 * v * Real.exp (-v ^ 2)) * ρ 0 x
  let h : ℝ → ℝ → ℝ := fun x v ↦ -(v * gx x v + E 0 x * gv x v)
  let f : ℝ → ℝ → ℝ → ℝ := fun s x v ↦ g x v + s * h x v
  have hc_nonneg : 0 ≤ c := by positivity
  have hPhi'_eq : ∀ x, HasDerivAt (fun y ↦ Φ 0 y) (-E 0 x) x := fun x ↦
    (((hasDerivAt_pow 2 x).neg).exp).congr_deriv (by simp [E]; ring)
  have hE_deriv : ∀ x, HasDerivAt (fun y ↦ E 0 y) (ρ 0 x) x := fun x ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x :=
      ((hasDerivAt_id x).const_mul 2).congr_deriv (by ring)
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * (-2 * x)) x :=
      (((hasDerivAt_pow 2 x).neg).exp).congr_deriv (by simp)
    exact (hp.mul he).congr_deriv (by simp only [ρ]; ring)
  have hgx_eq : ∀ x v, HasDerivAt (fun y ↦ g y v) (gx x v) x := fun x v ↦ by
    have hp : HasDerivAt (fun y : ℝ ↦ 2 - 4 * y ^ 2) (-8 * x) x :=
      ((hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 4)).congr_deriv
        (by simp; ring)
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2))
        (Real.exp (-x ^ 2) * (-2 * x)) x :=
      (((hasDerivAt_pow 2 x).neg).exp).congr_deriv (by simp)
    have hρ : HasDerivAt (fun y ↦ ρ 0 y) ((8 * x ^ 3 - 12 * x) * Real.exp (-x ^ 2)) x :=
      (hp.mul he).congr_deriv (by ring)
    exact (hρ.const_mul (c * Real.exp (-v ^ 2))).congr_deriv (by simp only [gx])
  have hgv_eq : ∀ x v, HasDerivAt (fun u ↦ g x u) (gv x v) v := fun x v ↦ by
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2)) (-2 * v * Real.exp (-v ^ 2)) v :=
      (((hasDerivAt_pow 2 v).neg).exp).congr_deriv (by simp; ring)
    exact ((he.const_mul c).mul_const (ρ 0 x)).congr_deriv (by simp only [gv])
  have hft_hasDeriv : ∀ s x v, HasDerivAt (fun r ↦ f r x v) (h x v) s := fun s x v ↦
    (((hasDerivAt_id s).mul_const (h x v)).const_add (g x v)).congr_deriv (by ring)
  have hft_diff : ∀ s ∈ Metric.ball (0 : ℝ) 1, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s :=
    fun s _ x v ↦ (hft_hasDeriv s x v).differentiableAt
  have hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f 0 y v) x := fun x v ↦ by
    have h0 : (fun y ↦ f 0 y v) = fun y ↦ g y v := funext fun y ↦ by simp [f]
    rw [h0]
    exact (hgx_eq x v).differentiableAt
  have hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f 0 x u) v := fun x v ↦ by
    have h0 : (fun u ↦ f 0 x u) = fun u ↦ g x u := funext fun u ↦ by simp [f]
    rw [h0]
    exact (hgv_eq x v).differentiableAt
  have hdx_val : ∀ x v, deriv (fun y ↦ f 0 y v) x = gx x v := fun x v ↦ by
    have h0 : (fun y ↦ f 0 y v) = fun y ↦ g y v := funext fun y ↦ by simp [f]
    rw [h0]
    exact (hgx_eq x v).deriv
  have hdv_val : ∀ x v, deriv (fun u ↦ f 0 x u) v = gv x v := fun x v ↦ by
    have h0 : (fun u ↦ f 0 x u) = fun u ↦ g x u := funext fun u ↦ by simp [f]
    rw [h0]
    exact (hgv_eq x v).deriv
  have hvlasov : ∀ x v, deriv (fun r ↦ f r x v) 0 + v * deriv (fun y ↦ f 0 y v) x +
      E 0 x * deriv (fun u ↦ f 0 x u) v = 0 := fun x v ↦ by
    rw [(hft_hasDeriv 0 x v).deriv, hdx_val, hdv_val]
    simp only [h]
    ring
  have hPhi'_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ Φ 0 z) y) x := fun x ↦ by
    have h1 : (fun y ↦ deriv (fun z ↦ Φ 0 z) y) = fun y ↦ -E 0 y :=
      funext fun y ↦ (hPhi'_eq y).deriv
    rw [h1]
    exact (hE_deriv x).neg.differentiableAt
  have hE_eq : ∀ x, E 0 x = -deriv (fun y ↦ Φ 0 y) x := fun x ↦ by
    rw [(hPhi'_eq x).deriv]
    ring
  have hpoisson : ∀ x, -deriv (fun y ↦ deriv (fun z ↦ Φ 0 z) y) x = ρ 0 x := fun x ↦ by
    have h1 : (fun y ↦ deriv (fun z ↦ Φ 0 z) y) = fun y ↦ -E 0 y :=
      funext fun y ↦ (hPhi'_eq y).deriv
    rw [h1]
    have h2 := (hE_deriv x).neg.deriv
    change deriv (fun y ↦ -E 0 y) x = -ρ 0 x at h2
    linarith
  have hrho : ∀ x, ρ 0 x = ∫ v : ℝ, f 0 x v := fun x ↦ by
    have h0 : (fun v ↦ f 0 x v) = fun v ↦ (c * ρ 0 x) * Real.exp (-1 * v ^ 2) :=
      funext fun v ↦ by simp [f, g]; ring
    rw [h0, integral_const_mul, integral_gaussian, div_one]
    have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    simp only [c, one_div]
    field_simp [hpi.ne']
  have hcont_g : Continuous (fun p : ℝ × ℝ ↦ g p.1 p.2) :=
    (continuous_const.mul (Real.continuous_exp.comp ((continuous_snd.pow 2).neg))).mul
      ((continuous_const.sub (continuous_const.mul (continuous_fst.pow 2))).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)))
  have hcont_gx : Continuous (fun p : ℝ × ℝ ↦ gx p.1 p.2) :=
    (continuous_const.mul (Real.continuous_exp.comp ((continuous_snd.pow 2).neg))).mul
      (((continuous_const.mul (continuous_fst.pow 3)).sub
        (continuous_const.mul continuous_fst)).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)))
  have hcont_gv : Continuous (fun p : ℝ × ℝ ↦ gv p.1 p.2) :=
    (continuous_const.mul ((continuous_const.mul continuous_snd).mul
      (Real.continuous_exp.comp ((continuous_snd.pow 2).neg)))).mul
      ((continuous_const.sub (continuous_const.mul (continuous_fst.pow 2))).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg)))
  have hcont_h : Continuous (fun p : ℝ × ℝ ↦ h p.1 p.2) :=
    ((continuous_snd.mul hcont_gx).add
      (((continuous_const.mul continuous_fst).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg))).mul hcont_gv)).neg
  have hexp_le1 : ∀ y : ℝ, Real.exp (-y ^ 2) ≤ 1 := fun y ↦
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
  have hpow_le : ∀ (a : ℝ) (k m : ℕ), k ≤ m → |a| ^ k ≤ |a| ^ m + 1 := fun a k m hkm ↦ by
    rcases le_total |a| 1 with ha | ha
    · linarith [pow_le_one₀ (n := k) (abs_nonneg a) ha, pow_nonneg (abs_nonneg a) m]
    · linarith [pow_le_pow_right₀ ha hkm]
  have hpoly_x : ∀ x : ℝ, |8 * x ^ 3 - 12 * x| ≤ 20 * (|x| ^ 3 + 1) := fun x ↦ by
    have h13 := hpow_le x 1 3 (by norm_num)
    calc |8 * x ^ 3 - 12 * x| ≤ |8 * x ^ 3| + |12 * x| := abs_sub _ _
      _ = 8 * |x| ^ 3 + 12 * |x| ^ 1 := by simp [abs_mul, abs_pow]
      _ ≤ 8 * (|x| ^ 3 + 1) + 12 * (|x| ^ 3 + 1) := by linarith
      _ = 20 * (|x| ^ 3 + 1) := by ring
  have hpoly_E : ∀ x : ℝ, |Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2))| ≤
      12 * (|x| ^ 3 + 1) := fun x ↦ by
    have h13 := hpow_le x 1 3 (by norm_num)
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    calc |Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2))|
        = Real.exp (-x ^ 2) * |4 * x - 8 * x ^ 3| := by
            rw [abs_mul, abs_of_nonneg hexpx]; ring_nf
      _ ≤ 1 * (|4 * x| + |8 * x ^ 3|) :=
            mul_le_mul (hexp_le1 x) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ = 4 * |x| ^ 1 + 8 * |x| ^ 3 := by simp [abs_mul, abs_pow]
      _ ≤ 4 * (|x| ^ 3 + 1) + 8 * (|x| ^ 3 + 1) := by linarith
      _ = 12 * (|x| ^ 3 + 1) := by ring
  have hh_bound : ∀ x v : ℝ, |h x v| ≤
      (44 * c) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) *
        ((|v| ^ 1 + 1) * Real.exp (-v ^ 2)) := by
    intro x v
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hpx := hpoly_x x
    have hpE := hpoly_E x
    have hterm : h x v = c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) *
        (-v * (8 * x ^ 3 - 12 * x) +
          2 * v * (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2)))) := by
      simp only [h, gx, gv, E, ρ]
      ring
    rw [hterm, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hexpv,
      abs_of_nonneg hexpx]
    have hsum : |-v * (8 * x ^ 3 - 12 * x) +
        2 * v * (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2)))| ≤
        44 * (|x| ^ 3 + 1) * (|v| ^ 1 + 1) := by
      have hv1 : |v| ≤ |v| ^ 1 + 1 := by simp
      calc |-v * (8 * x ^ 3 - 12 * x) +
            2 * v * (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2)))|
          ≤ |-v * (8 * x ^ 3 - 12 * x)| +
              |2 * v * (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2)))| := abs_add_le _ _
        _ = |v| * |8 * x ^ 3 - 12 * x| +
              2 * |v| * |Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2))| := by
            simp [abs_mul]
        _ ≤ |v| * (20 * (|x| ^ 3 + 1)) + 2 * |v| * (12 * (|x| ^ 3 + 1)) := by gcongr
        _ = 44 * (|x| ^ 3 + 1) * |v| := by ring
        _ ≤ 44 * (|x| ^ 3 + 1) * (|v| ^ 1 + 1) := by gcongr
    calc c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) *
          |-v * (8 * x ^ 3 - 12 * x) +
            2 * v * (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2)))|
        ≤ c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) *
            (44 * (|x| ^ 3 + 1) * (|v| ^ 1 + 1)) := by gcongr
      _ = (44 * c) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) *
            ((|v| ^ 1 + 1) * Real.exp (-v ^ 2)) := by ring
  have hg_bound : ∀ x v : ℝ, |g x v| ≤
      (6 * c) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) *
        ((|v| ^ 0 + 1) * Real.exp (-v ^ 2)) := by
    intro x v
    have h23 := hpow_le x 2 3 (by norm_num)
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hρ : |2 - 4 * x ^ 2| ≤ 6 * (|x| ^ 3 + 1) := by
      calc |2 - 4 * x ^ 2| ≤ |(2 : ℝ)| + |4 * x ^ 2| := abs_sub _ _
        _ = 2 + 4 * |x| ^ 2 := by simp [abs_mul, abs_pow]
        _ ≤ 2 + 4 * (|x| ^ 3 + 1) := by linarith
        _ ≤ 6 * (|x| ^ 3 + 1) := by linarith [pow_nonneg (abs_nonneg x) 3]
    have hterm : g x v = c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) * (2 - 4 * x ^ 2) := by
      simp only [g, ρ]
      ring
    rw [hterm, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hexpv,
      abs_of_nonneg hexpx]
    have h2v : (1 : ℝ) ≤ |v| ^ 0 + 1 := by simp
    calc c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) * |2 - 4 * x ^ 2|
        ≤ c * Real.exp (-v ^ 2) * Real.exp (-x ^ 2) * (6 * (|x| ^ 3 + 1)) := by gcongr
      _ = (6 * c) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) * (1 * Real.exp (-v ^ 2)) := by ring
      _ ≤ (6 * c) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) *
            ((|v| ^ 0 + 1) * Real.exp (-v ^ 2)) := by gcongr
  have hvf_int : ∀ s : ℝ, Integrable (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) volume := fun s ↦ by
    have hcont : Continuous (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) :=
      continuous_snd.mul (hcont_g.add (continuous_const.mul hcont_h))
    refine integrable_of_bound_abs_pow_exp ((12 + 88 * |s|) * c) 3 2 _ hcont fun p ↦ ?_
    have h1 := hg_bound p.1 p.2
    have h2 := hh_bound p.1 p.2
    have hv12 := hpow_le p.2 1 2 (by norm_num)
    have hv1_2 : |p.2| * (|p.2| ^ 0 + 1) ≤ 2 * (|p.2| ^ 2 + 1) := by
      have h12 : |p.2| ≤ |p.2| ^ 2 + 1 := by simpa using hv12
      simp only [pow_zero]
      linarith [abs_nonneg p.2]
    have hv1_2' : |p.2| * (|p.2| ^ 1 + 1) ≤ 2 * (|p.2| ^ 2 + 1) := by
      have h12 : |p.2| ≤ |p.2| ^ 2 + 1 := by simpa using hv12
      have h22 : |p.2| ^ 2 ≤ |p.2| ^ 2 + 1 := by linarith
      simp only [pow_one]
      nlinarith [abs_nonneg p.2]
    have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs]
    have hadd_p : |g p.1 p.2 + s * h p.1 p.2| ≤ |g p.1 p.2| + |s| * |h p.1 p.2| := by
      calc |g p.1 p.2 + s * h p.1 p.2|
          ≤ |g p.1 p.2| + |s * h p.1 p.2| := abs_add_le _ _
        _ = |g p.1 p.2| + |s| * |h p.1 p.2| := by rw [abs_mul s (h p.1 p.2)]
    calc |p.2 * f s p.1 p.2|
        = |p.2| * |g p.1 p.2 + s * h p.1 p.2| := abs_mul _ _
      _ ≤ |p.2| * (|g p.1 p.2| + |s| * |h p.1 p.2|) := by gcongr
      _ ≤ |p.2| * ((6 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 0 + 1) * Real.exp (-p.2 ^ 2)) +
            |s| * ((44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2)))) := by gcongr
      _ = (6 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| * (|p.2| ^ 0 + 1)) * Real.exp (-p.2 ^ 2)) +
            |s| * (44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| * (|p.2| ^ 1 + 1)) * Real.exp (-p.2 ^ 2)) := by ring
      _ ≤ (6 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((2 * (|p.2| ^ 2 + 1)) * Real.exp (-p.2 ^ 2)) +
            |s| * (44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((2 * (|p.2| ^ 2 + 1)) * Real.exp (-p.2 ^ 2)) := by gcongr
      _ = ((12 + 88 * |s|) * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hvdt_eq : (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) 0) =
      fun p ↦ p.2 * h p.1 p.2 :=
    funext fun p ↦ by rw [(hft_hasDeriv 0 p.1 p.2).deriv]
  have hvdt_cont : Continuous (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) 0) := by
    rw [hvdt_eq]
    exact continuous_snd.mul hcont_h
  have hbound_int : Integrable (fun p : ℝ × ℝ ↦
      (88 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
        ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2))) volume := by
    refine integrable_of_bound_abs_pow_exp (88 * c) 3 2 _ (by fun_prop) fun p ↦ ?_
    rw [Real.norm_of_nonneg (by positivity)]
  have hbound : ∀ᵐ (p : ℝ × ℝ) ∂volume, ∀ s ∈ Metric.ball (0 : ℝ) 1,
      ‖p.2 * deriv (fun r ↦ f r p.1 p.2) s‖ ≤
        (88 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
          ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) :=
    Filter.Eventually.of_forall fun (p : ℝ × ℝ) s _ ↦ by
      rw [(hft_hasDeriv s p.1 p.2).deriv, Real.norm_eq_abs, abs_mul]
      have hv1_2' : |p.2| * (|p.2| ^ 1 + 1) ≤ 2 * (|p.2| ^ 2 + 1) := by
        have h12 : |p.2| ≤ |p.2| ^ 2 + 1 := by simpa using hpow_le p.2 1 2 (by norm_num)
        have h22 : |p.2| ^ 2 ≤ |p.2| ^ 2 + 1 := by linarith
        simp only [pow_one]
        nlinarith [abs_nonneg p.2]
      have h2 := hh_bound p.1 p.2
      have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
      have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
      calc |p.2| * |h p.1 p.2|
          ≤ |p.2| * ((44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 1 + 1) * Real.exp (-p.2 ^ 2))) := by gcongr
        _ = (44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| * (|p.2| ^ 1 + 1)) * Real.exp (-p.2 ^ 2)) := by ring
        _ ≤ (44 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((2 * (|p.2| ^ 2 + 1)) * Real.exp (-p.2 ^ 2)) := by gcongr
        _ = (88 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
              ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hv2x_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f 0 y p.2) p.1) volume := by
    have heq : (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f 0 y p.2) p.1) =
        fun p ↦ p.2 ^ 2 * gx p.1 p.2 := funext fun p ↦ by rw [hdx_val]
    rw [heq]
    refine integrable_of_bound_abs_pow_exp (20 * c) 3 2 _
      ((continuous_snd.pow 2).mul hcont_gx) fun p ↦ ?_
    have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
    have hv22 : |p.2| ^ 2 ≤ |p.2| ^ 2 + 1 := by linarith
    have hpx := hpoly_x p.1
    rw [Real.norm_eq_abs]
    have hterm : p.2 ^ 2 * gx p.1 p.2 =
        c * ((8 * p.1 ^ 3 - 12 * p.1) * Real.exp (-p.1 ^ 2)) *
          (p.2 ^ 2 * Real.exp (-p.2 ^ 2)) := by
      simp only [gx]
      ring
    rw [hterm, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hexpx,
      abs_of_nonneg hexpv, abs_pow]
    calc c * (|8 * p.1 ^ 3 - 12 * p.1| * Real.exp (-p.1 ^ 2)) * (|p.2| ^ 2 * Real.exp (-p.2 ^ 2))
        ≤ c * ((20 * (|p.1| ^ 3 + 1)) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by gcongr
      _ = (20 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hEvdv_int : Integrable (fun p : ℝ × ℝ ↦
      E 0 p.1 * (p.2 * deriv (fun u ↦ f 0 p.1 u) p.2)) volume := by
    have heq : (fun p : ℝ × ℝ ↦ E 0 p.1 * (p.2 * deriv (fun u ↦ f 0 p.1 u) p.2)) =
        fun p ↦ E 0 p.1 * (p.2 * gv p.1 p.2) := funext fun p ↦ by rw [hdv_val]
    rw [heq]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ E 0 p.1 * (p.2 * gv p.1 p.2)) :=
      ((continuous_const.mul continuous_fst).mul
        (Real.continuous_exp.comp ((continuous_fst.pow 2).neg))).mul (continuous_snd.mul hcont_gv)
    refine integrable_of_bound_abs_pow_exp (24 * c) 3 2 _ hcont fun p ↦ ?_
    have hexpx : 0 ≤ Real.exp (-p.1 ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-p.2 ^ 2) := (Real.exp_pos _).le
    have hv22 : |p.2| ^ 2 ≤ |p.2| ^ 2 + 1 := by linarith
    have hpE := hpoly_E p.1
    rw [Real.norm_eq_abs]
    have hterm : E 0 p.1 * (p.2 * gv p.1 p.2) =
        -(2 * c) * ((Real.exp (-p.1 ^ 2) * (2 * p.1 * (2 - 4 * p.1 ^ 2))) * Real.exp (-p.1 ^ 2)) *
          (p.2 ^ 2 * Real.exp (-p.2 ^ 2)) := by
      simp only [E, gv, ρ]
      ring
    have heq1 : |E 0 p.1 * (p.2 * gv p.1 p.2)| =
        2 * c * (|Real.exp (-p.1 ^ 2) * (2 * p.1 * (2 - 4 * p.1 ^ 2))| * Real.exp (-p.1 ^ 2)) *
          (|p.2| ^ 2 * Real.exp (-p.2 ^ 2)) := by
      rw [hterm, abs_mul _ (p.2 ^ 2 * Real.exp (-p.2 ^ 2)), abs_mul (-(2 * c)) _, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c), abs_mul _ (Real.exp (-p.1 ^ 2)),
        abs_of_nonneg hexpx, abs_mul (p.2 ^ 2) (Real.exp (-p.2 ^ 2)), abs_pow,
        abs_of_nonneg hexpv, mul_assoc]
    rw [heq1]
    calc 2 * c * (|Real.exp (-p.1 ^ 2) * (2 * p.1 * (2 - 4 * p.1 ^ 2))| * Real.exp (-p.1 ^ 2)) *
          (|p.2| ^ 2 * Real.exp (-p.2 ^ 2))
        ≤ 2 * c * ((12 * (|p.1| ^ 3 + 1)) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by gcongr
      _ = (24 * c) * ((|p.1| ^ 3 + 1) * Real.exp (-p.1 ^ 2)) *
            ((|p.2| ^ 2 + 1) * Real.exp (-p.2 ^ 2)) := by ring
  have hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f 0 y v) x) volume := fun v ↦ by
    have heq : (fun x ↦ deriv (fun y ↦ f 0 y v) x) = fun x ↦ gx x v :=
      funext fun x ↦ hdx_val x v
    rw [heq]
    have hcont : Continuous (fun x ↦ gx x v) :=
      continuous_const.mul
        (((continuous_const.mul (continuous_pow 3)).sub (continuous_const.mul continuous_id)).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg)))
    refine integrable_1d_of_bound_abs_pow_exp (20 * c * Real.exp (-v ^ 2)) 3 _ hcont fun x ↦ ?_
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hpx := hpoly_x x
    rw [Real.norm_eq_abs,
      show gx x v = c * Real.exp (-v ^ 2) * ((8 * x ^ 3 - 12 * x) * Real.exp (-x ^ 2)) from rfl,
      abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hexpv,
      abs_of_nonneg hexpx]
    calc c * Real.exp (-v ^ 2) * (|8 * x ^ 3 - 12 * x| * Real.exp (-x ^ 2))
        ≤ c * Real.exp (-v ^ 2) * ((20 * (|x| ^ 3 + 1)) * Real.exp (-x ^ 2)) := by gcongr
      _ = 20 * c * Real.exp (-v ^ 2) * ((|x| ^ 3 + 1) * Real.exp (-x ^ 2)) := by ring
  have hfv_int : ∀ x, Integrable (fun v ↦ f 0 x v) volume := fun x ↦ by
    have heq : (fun v ↦ f 0 x v) = fun v ↦ g x v := funext fun v ↦ by simp [f]
    rw [heq]
    have hcont : Continuous (fun v ↦ g x v) :=
      (continuous_const.mul (Real.continuous_exp.comp ((continuous_pow 2).neg))).mul
        continuous_const
    refine integrable_1d_of_bound_abs_pow_exp (c * |ρ 0 x|) 0 _ hcont fun v ↦ ?_
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    rw [Real.norm_eq_abs, show g x v = c * Real.exp (-v ^ 2) * ρ 0 x from rfl,
      abs_mul, abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg hexpv]
    have hv0 : (1 : ℝ) ≤ |v| ^ 0 + 1 := by simp
    calc c * Real.exp (-v ^ 2) * |ρ 0 x|
        = c * |ρ 0 x| * (1 * Real.exp (-v ^ 2)) := by ring
      _ ≤ c * |ρ 0 x| * ((|v| ^ 0 + 1) * Real.exp (-v ^ 2)) := by gcongr
  have hvdv_int : ∀ x, Integrable (fun v ↦ v * deriv (fun u ↦ f 0 x u) v) volume := fun x ↦ by
    have heq : (fun v ↦ v * deriv (fun u ↦ f 0 x u) v) = fun v ↦ v * gv x v :=
      funext fun v ↦ by rw [hdv_val]
    rw [heq]
    have hcont : Continuous (fun v ↦ v * gv x v) :=
      continuous_id.mul
        ((continuous_const.mul ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg)))).mul continuous_const)
    refine integrable_1d_of_bound_abs_pow_exp (2 * c * |ρ 0 x|) 2 _ hcont fun v ↦ ?_
    have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
    have hv22 : |v| ^ 2 ≤ |v| ^ 2 + 1 := by linarith
    rw [Real.norm_eq_abs,
      show v * gv x v = -(2 * c * ρ 0 x) * (v ^ 2 * Real.exp (-v ^ 2)) by simp only [gv]; ring,
      abs_mul _ (v ^ 2 * Real.exp (-v ^ 2)), abs_neg, abs_mul (2 * c) (ρ 0 x),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * c),
      abs_mul (v ^ 2) (Real.exp (-v ^ 2)), abs_pow, abs_of_nonneg hexpv]
    gcongr
  have hrhoE_int : Integrable (fun x ↦ ρ 0 x * E 0 x) volume := by
    have hcont : Continuous (fun x ↦ ρ 0 x * E 0 x) :=
      ((continuous_const.sub (continuous_const.mul (continuous_pow 2))).mul
        (Real.continuous_exp.comp ((continuous_pow 2).neg))).mul
        ((continuous_const.mul continuous_id).mul
          (Real.continuous_exp.comp ((continuous_pow 2).neg)))
    refine integrable_1d_of_bound_abs_pow_exp 12 3 _ hcont fun x ↦ ?_
    have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
    have hpE := hpoly_E x
    rw [Real.norm_eq_abs,
      show ρ 0 x * E 0 x = (Real.exp (-x ^ 2) * (2 * x * (2 - 4 * x ^ 2))) * Real.exp (-x ^ 2) by
        simp only [ρ, E]; ring,
      abs_mul, abs_of_nonneg hexpx]
    simpa [mul_assoc] using mul_le_mul_of_nonneg_right hpE hexpx
  have hdecay_x : ∀ v, Tendsto (fun x ↦ f 0 x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f 0 x v) atTop (𝓝 0) := fun v ↦ by
    have heq : (fun x ↦ f 0 x v) =
        fun x ↦ c * Real.exp (-v ^ 2) *
          (2 * Real.exp (-x ^ 2) - 4 * (x ^ 2 * Real.exp (-x ^ 2))) := by
      ext x
      simp only [f, g, ρ]
      ring
    rw [heq]
    have ht0 := abs_pow_mul_exp_neg_sq_tendsto 0
    have ht2 := abs_pow_mul_exp_neg_sq_tendsto 2
    have h0bot : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atBot (𝓝 0) := by
      simpa only [pow_zero, one_mul] using ht0.1
    have h0top : Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      simpa only [pow_zero, one_mul] using ht0.2
    have h2bot : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) atBot (𝓝 0) := by
      simpa only [sq_abs] using ht2.1
    have h2top : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2)) atTop (𝓝 0) := by
      simpa only [sq_abs] using ht2.2
    refine ⟨?_, ?_⟩
    · simpa using ((h0bot.const_mul 2).sub (h2bot.const_mul 4)).const_mul (c * Real.exp (-v ^ 2))
    · simpa using ((h0top.const_mul 2).sub (h2top.const_mul 4)).const_mul (c * Real.exp (-v ^ 2))
  have hdecay_vf : ∀ x, Tendsto (fun v ↦ v * f 0 x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ v * f 0 x v) atTop (𝓝 0) := fun x ↦ by
    have ht1 := abs_pow_mul_exp_neg_sq_tendsto 1
    have hle : ∀ v : ℝ, |v * f 0 x v| ≤ (c * |ρ 0 x|) * (|v| ^ 1 * Real.exp (-v ^ 2)) := fun v ↦ by
      have hexpv : 0 ≤ Real.exp (-v ^ 2) := (Real.exp_pos _).le
      rw [show v * f 0 x v = (c * ρ 0 x) * (v * Real.exp (-v ^ 2)) by simp [f, g]; ring,
        abs_mul (c * ρ 0 x) _, abs_mul c (ρ 0 x), abs_of_nonneg hc_nonneg,
        abs_mul v (Real.exp (-v ^ 2)), abs_of_nonneg hexpv, pow_one, mul_assoc]
    have hbot : Tendsto (fun v : ℝ ↦ (c * |ρ 0 x|) * (|v| ^ 1 * Real.exp (-v ^ 2)))
        atBot (𝓝 0) := by
      simpa using ht1.1.const_mul (c * |ρ 0 x|)
    have htop : Tendsto (fun v : ℝ ↦ (c * |ρ 0 x|) * (|v| ^ 1 * Real.exp (-v ^ 2)))
        atTop (𝓝 0) := by
      simpa using ht1.2.const_mul (c * |ρ 0 x|)
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbot
          (fun v ↦ norm_nonneg _) (fun v ↦ by simpa [Real.norm_eq_abs] using hle v)),
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
          (fun v ↦ norm_nonneg _) (fun v ↦ by simpa [Real.norm_eq_abs] using hle v))⟩
  have hdecay_E : Tendsto (fun x ↦ E 0 x) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ E 0 x) atTop (𝓝 0) := by
    have ht1 := abs_pow_mul_exp_neg_sq_tendsto 1
    have hle : ∀ x : ℝ, |E 0 x| ≤ 2 * (|x| ^ 1 * Real.exp (-x ^ 2)) := fun x ↦ by
      have hexpx : 0 ≤ Real.exp (-x ^ 2) := (Real.exp_pos _).le
      rw [show E 0 x = 2 * (x * Real.exp (-x ^ 2)) by simp only [E]; ring, abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hexpx, pow_one]
    have hbot : Tendsto (fun x : ℝ ↦ 2 * (|x| ^ 1 * Real.exp (-x ^ 2))) atBot (𝓝 0) := by
      simpa using ht1.1.const_mul 2
    have htop : Tendsto (fun x : ℝ ↦ 2 * (|x| ^ 1 * Real.exp (-x ^ 2))) atTop (𝓝 0) := by
      simpa using ht1.2.const_mul 2
    exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbot
          (fun x ↦ norm_nonneg _) (fun x ↦ by simpa [Real.norm_eq_abs] using hle x)),
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
          (fun x ↦ norm_nonneg _) (fun x ↦ by simpa [Real.norm_eq_abs] using hle x))⟩
  have hf_nz : f 0 0 0 ≠ 0 := by
    simp only [f, g, ρ, c]
    norm_num
    positivity
  have hmom : deriv (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v) 0 = 0 :=
    (vlasov_continuousMomentum_deriv_eq_zero (one_pos : (0 : ℝ) < 1)
      hft_diff hfx_diff hfv_diff hvlasov hPhi'_diff hE_eq hpoisson hrho
      (Filter.Eventually.of_forall hvf_int) hvdt_cont.aestronglyMeasurable
      hbound_int hbound hv2x_int hEvdv_int hdx_int hfv_int hvdv_int hrhoE_int
      hdecay_x hdecay_vf (rfl : (0 : ℝ) ^ 2 = 0 ^ 2) hdecay_E)
  exact ⟨f, Φ, E, ρ, 0, 1, one_pos, hft_diff, hfx_diff, hfv_diff, hvlasov,
    hPhi'_diff, hE_eq, hpoisson, hrho, Filter.Eventually.of_forall hvf_int,
    hvdt_cont.aestronglyMeasurable, ⟨_, hbound_int, hbound⟩, hv2x_int, hEvdv_int,
    hdx_int, hfv_int, hvdv_int, hrhoE_int, hdecay_x, hdecay_vf, ⟨0, 0, rfl, hdecay_E⟩,
    hf_nz, hmom⟩

end ContinuousConservationWitnesses

end Papers.arxiv_2606_31662
