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

public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Papers.arxiv_2606_31662.LowRankVlasov

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Positivity-Preserving Low-Rank Correction on $K$ and $L$ (`PP-KL`)

Formalizes Section 3 of Kormann, Nazarov, and Wen (`arXiv:2606.31662v1`):

1. **Positivity-preserving correction problems (Eqs. (3.1), (3.3), (3.5))**: additive
   perturbations $\mathbf{K} = \widetilde{\mathbf{K}} + \delta\mathbf{K}$ (and symmetrically
   $\mathbf{L} = \widetilde{\mathbf{L}} + \delta\mathbf{L}$) minimizing $\|\delta\mathbf{K}\|_F$
   subject to $-\delta\mathbf{K}\mathbf{V}^\top \preceq \widetilde{\mathbf{K}}\mathbf{V}^\top$,
   with transpose duality between the $\mathbf{K}$- and $\mathbf{L}$-problems.
2. **Error control bound (Eq. (3.2))**: triangle and submultiplicative Frobenius norm estimates
   $\|\mathbf{F} - \mathbf{F}_a\|_F \le \|\widetilde{\mathbf{F}} - \mathbf{F}_a\|_F +
   \|\delta\mathbf{K}\|_F \|\mathbf{V}\|_F$, sharpened to
   $\|\widetilde{\mathbf{F}} - \mathbf{F}_a\|_F + \|\delta\mathbf{K}\|_F$ when
   $\mathbf{V}^\top\mathbf{V} = \mathbf{I}_r$.
3. **Proposition 3.1 (Row Separability, Eq. (3.4))**: exact equivalence between the matrix
   Frobenius optimization problem (Eq. (3.3)) and the $N_x$ independent vector quadratic programs
   `Optimization.IsQPPrimalOpt (2 • 1) 0 (-V) ((K_tilde * Vᵀ) i) (δK i)`, plus optimality of
   $\delta\mathbf{K}_i = \mathbf{0}$ on already-nonnegative rows.
4. **KKT conditions, Proposition 3.2 (Active-Set Sparsity), and closed-form primal-dual solution
   (Eq. (3.7))**: KKT stationarity
   $\mathbf{x}^\star = -\frac{1}{2}\mathbf{A}^\top \boldsymbol{\lambda}$, span inclusion in the
   strictly active constraint rows, the non-degenerate active-set bound $|\mathcal{S}_+| \le r$,
   and exact primal-dual optimality of
   $\boldsymbol{\mu}^\star =
     -2(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$ and
   $\delta\mathbf{K}^\star = -\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star =
     \mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
     \mathbf{y}_{\mathcal{S}}$ (see `README.md#formalization-notes` regarding the sign in
     Eq. (3.7)).
5. **Algorithm 2 structure preservation**: positivity and column-orthonormality invariance under
   `PP-KL` with QR re-orthogonalization.

## Main declarations

- `Papers.arxiv_2606_31662.IsPositivityKLFeasible`,
  `Papers.arxiv_2606_31662.isPositivityKLFeasible_iff_entrywiseNonneg`,
  `Papers.arxiv_2606_31662.IsPositivityKLOpt`,
  `Papers.arxiv_2606_31662.IsPositivityLFeasible`,
  `Papers.arxiv_2606_31662.IsPositivityLOpt`,
  `Papers.arxiv_2606_31662.isPositivityKLOpt_iff_isPositivityLOpt`.
- `Papers.arxiv_2606_31662.positivityKL_error_bound`,
  `Papers.arxiv_2606_31662.positivityKL_error_bound_orthonormal`.
- `Papers.arxiv_2606_31662.klRowSubproblemFeasible_iff`,
  `Papers.arxiv_2606_31662.qpObj_two_eye_eq_norm_sq`,
  `Papers.arxiv_2606_31662.frobeniusNorm_sq_eq_sum_qpObj`,
  `Papers.arxiv_2606_31662.rowSeparability_opt_iff`,
  `Papers.arxiv_2606_31662.rowSeparability_zero_row_opt`.
- `Papers.arxiv_2606_31662.qpLagrangian`, `Papers.arxiv_2606_31662.strictlyActiveSet`,
  `Papers.arxiv_2606_31662.strictlyActiveSet_subset_eq`,
  `Papers.arxiv_2606_31662.kkt_opt_eq_neg_half_transpose_mulVec`,
  `Papers.arxiv_2606_31662.kkt_opt_mem_span_strictlyActive`,
  `Papers.arxiv_2606_31662.activeSet_sparsity_of_linearIndependent`.
- `Papers.arxiv_2606_31662.gramMatrix_posDef_of_linearIndependent_rows`,
  `Papers.arxiv_2606_31662.closedFormDual`, `Papers.arxiv_2606_31662.closedFormPrimal`,
  `Papers.arxiv_2606_31662.closedFormPrimalDual_stationarity_and_feasible`,
  `Papers.arxiv_2606_31662.closedFormPrimalDual_isQPKKT`.
- `Papers.arxiv_2606_31662.IsPPKLStep`,
  `Papers.arxiv_2606_31662.ppklStep_preserves_positivity_and_orthonormal`.

## Source correspondence

- `vlasov.tex` (`arXiv:2606.31662v1`):
  - Section 3.1 (Eqs. (3.1)–(3.5), Proposition 3.1 Row Separability).
  - Section 3.2 (Eqs. (3.6)–(3.7), Proposition 3.2 Active-Set Sparsity). Note: repairs the sign in
    $\delta\mathbf{K}^\star = -\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star =
    \mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
    \mathbf{y}_{\mathcal{S}}$ required by KKT stationarity (`vlasov.tex:351, 362`); see
    `README.md#formalization-notes` and `cfpd_unrepaired_sign_counterexample` in
    `NonVacuityWitnesses.lean`.
  - Section 3.3 (Algorithm 2).
-/

public section

namespace Papers.arxiv_2606_31662

open Matrix Set Optimization
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### Positivity-Preserving Correction Problems and Error Bound -/

section PositivityKLDefs

/-- Feasibility for the $\mathbf{K}$-correction problem (Eq. (3.3)):
$-\delta\mathbf{K}\mathbf{V}^\top \preceq \widetilde{\mathbf{K}}\mathbf{V}^\top$. -/
@[nolint defsWithUnderscore]
def IsPositivityKLFeasible {nx nv r : Type*} [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) : Prop :=
  EntrywiseLe (-(δK * Vᵀ)) (K_tilde * Vᵀ)

lemma isPositivityKLFeasible_def {nx nv r : Type*} [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) :
    IsPositivityKLFeasible K_tilde V δK = EntrywiseLe (-(δK * Vᵀ)) (K_tilde * Vᵀ) := by rfl

/-- Equivalence between `IsPositivityKLFeasible` and entrywise nonnegativity of the corrected
distribution matrix $(\widetilde{\mathbf{K}} + \delta\mathbf{K})\mathbf{V}^\top \succeq \mathbf{0}$
(Eq. (3.1)). -/
theorem isPositivityKLFeasible_iff_entrywiseNonneg {nx nv r : Type*} [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) :
    IsPositivityKLFeasible K_tilde V δK ↔ EntrywiseNonneg ((K_tilde + δK) * Vᵀ) := by
  rw [isPositivityKLFeasible_def, Matrix.add_mul, entrywiseNonneg_add_iff_neg_le]

/-- Global optimality for the $\mathbf{K}$-correction problem (Eq. (3.3)):
$\delta\mathbf{K}$ is feasible and minimizes $\|\delta\mathbf{K}\|_F$. -/
@[nolint defsWithUnderscore]
def IsPositivityKLOpt {nx nv r : Type*} [Fintype nx] [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) : Prop :=
  IsPositivityKLFeasible K_tilde V δK ∧
    ∀ δK' : Matrix nx r ℝ, IsPositivityKLFeasible K_tilde V δK' → ‖δK‖ ≤ ‖δK'‖

/-- Explicit unfolding of `IsPositivityKLOpt`. -/
theorem isPositivityKLOpt_iff {nx nv r : Type*} [Fintype nx] [Fintype r]
    {K_tilde : Matrix nx r ℝ} {V : Matrix nv r ℝ} {δK : Matrix nx r ℝ} :
    IsPositivityKLOpt K_tilde V δK ↔
      IsPositivityKLFeasible K_tilde V δK ∧
        ∀ δK' : Matrix nx r ℝ, IsPositivityKLFeasible K_tilde V δK' → ‖δK‖ ≤ ‖δK'‖ := by
  exact Iff.rfl

/-- Feasibility for the symmetric $\mathbf{L}$-correction problem (Eq. (3.5)):
$-\delta\mathbf{L}\mathbf{X}^\top \preceq \widetilde{\mathbf{L}}\mathbf{X}^\top$. -/
@[nolint defsWithUnderscore]
def IsPositivityLFeasible {nx nv r : Type*} [Fintype r]
    (L_tilde : Matrix nv r ℝ) (X : Matrix nx r ℝ) (δL : Matrix nv r ℝ) : Prop :=
  EntrywiseLe (-(δL * Xᵀ)) (L_tilde * Xᵀ)

lemma isPositivityLFeasible_def {nx nv r : Type*} [Fintype r]
    (L_tilde : Matrix nv r ℝ) (X : Matrix nx r ℝ) (δL : Matrix nv r ℝ) :
    IsPositivityLFeasible L_tilde X δL = EntrywiseLe (-(δL * Xᵀ)) (L_tilde * Xᵀ) := by rfl

/-- Global optimality for the symmetric $\mathbf{L}$-correction problem (Eq. (3.5)). -/
@[nolint defsWithUnderscore]
def IsPositivityLOpt {nx nv r : Type*} [Fintype nv] [Fintype r]
    (L_tilde : Matrix nv r ℝ) (X : Matrix nx r ℝ) (δL : Matrix nv r ℝ) : Prop :=
  IsPositivityLFeasible L_tilde X δL ∧
    ∀ δL' : Matrix nv r ℝ, IsPositivityLFeasible L_tilde X δL' → ‖δL‖ ≤ ‖δL'‖

theorem isPositivityLOpt_iff {nx nv r : Type*} [Fintype nv] [Fintype r]
    {L_tilde : Matrix nv r ℝ} {X : Matrix nx r ℝ} {δL : Matrix nv r ℝ} :
    IsPositivityLOpt L_tilde X δL ↔
      IsPositivityLFeasible L_tilde X δL ∧
        ∀ δL' : Matrix nv r ℝ, IsPositivityLFeasible L_tilde X δL' → ‖δL‖ ≤ ‖δL'‖ := by
  exact Iff.rfl

/-- Equivalence between `IsPositivityLFeasible` and entrywise nonnegativity of
$\mathbf{X}(\widetilde{\mathbf{L}} + \delta\mathbf{L})^\top \succeq \mathbf{0}$. -/
theorem isPositivityLFeasible_iff_entrywiseNonneg {nx nv r : Type*} [Fintype r]
    (L_tilde : Matrix nv r ℝ) (X : Matrix nx r ℝ) (δL : Matrix nv r ℝ) :
    IsPositivityLFeasible L_tilde X δL ↔ EntrywiseNonneg (X * (L_tilde + δL)ᵀ) := by
  have htrans : ∀ M : Matrix nv nx ℝ, EntrywiseNonneg M ↔ EntrywiseNonneg Mᵀ := fun M ↦ by
    simp only [entrywiseNonneg_iff]
    exact ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩
  rw [IsPositivityLFeasible, ← entrywiseNonneg_add_iff_neg_le, ← Matrix.add_mul,
    htrans, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Structural equivalence between the $\mathbf{K}$-correction problem (Eq. (3.3)) and the
$\mathbf{L}$-correction problem (Eq. (3.5)) (Section 3.1). -/
theorem isPositivityKLOpt_iff_isPositivityLOpt {nx nv r : Type*}
    [Fintype nx] [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) :
    IsPositivityKLOpt K_tilde V δK ↔ IsPositivityLOpt K_tilde V δK := by exact Iff.rfl

/-- Error control bound (Eq. (3.2)): for $\mathbf{F} = \widetilde{\mathbf{F}} +
\delta\mathbf{F}$ with $\widetilde{\mathbf{F}} = \widetilde{\mathbf{K}}\mathbf{V}^\top$ and
$\delta\mathbf{F} = \delta\mathbf{K}\mathbf{V}^\top$,
$\|\mathbf{F} - \mathbf{F}_a\|_F \le \|\widetilde{\mathbf{F}} - \mathbf{F}_a\|_F +
\|\delta\mathbf{K}\|_F \|\mathbf{V}\|_F$. -/
theorem positivityKL_error_bound {nx nv r : Type*} [Fintype nx] [Fintype nv] [Fintype r]
    (K_tilde δK : Matrix nx r ℝ) (V : Matrix nv r ℝ) (F_a : Matrix nx nv ℝ) :
    ‖(K_tilde + δK) * Vᵀ - F_a‖ ≤ ‖K_tilde * Vᵀ - F_a‖ + ‖δK‖ * ‖V‖ := by
  have hdecomp : (K_tilde + δK) * Vᵀ - F_a = δK * Vᵀ + (K_tilde * Vᵀ - F_a) := by
    rw [Matrix.add_mul]
    abel
  calc ‖(K_tilde + δK) * Vᵀ - F_a‖
      = ‖δK * Vᵀ + (K_tilde * Vᵀ - F_a)‖ := by rw [hdecomp]
    _ ≤ ‖δK * Vᵀ‖ + ‖K_tilde * Vᵀ - F_a‖ := norm_add_le _ _
    _ = ‖K_tilde * Vᵀ - F_a‖ + ‖δK * Vᵀ‖ := add_comm _ _
    _ ≤ ‖K_tilde * Vᵀ - F_a‖ + ‖δK‖ * ‖Vᵀ‖ := by gcongr; exact Matrix.frobenius_norm_mul _ _
    _ = ‖K_tilde * Vᵀ - F_a‖ + ‖δK‖ * ‖V‖ := by rw [Matrix.frobenius_norm_transpose]

/-- Sharpened error control bound when $\mathbf{V}$ has orthonormal columns:
$\|(\widetilde{\mathbf{K}} + \delta\mathbf{K})\mathbf{V}^\top - \mathbf{F}_a\|_F \le
\|\widetilde{\mathbf{K}}\mathbf{V}^\top - \mathbf{F}_a\|_F + \|\delta\mathbf{K}\|_F$. -/
theorem positivityKL_error_bound_orthonormal {nx nv r : Type*} [Fintype nx] [Fintype nv]
    [Fintype r] [DecidableEq r] (K_tilde δK : Matrix nx r ℝ) {V : Matrix nv r ℝ}
    (hV : HasOrthonormalCols V) (F_a : Matrix nx nv ℝ) :
    ‖(K_tilde + δK) * Vᵀ - F_a‖ ≤ ‖K_tilde * Vᵀ - F_a‖ + ‖δK‖ := by
  have hdecomp : (K_tilde + δK) * Vᵀ - F_a = δK * Vᵀ + (K_tilde * Vᵀ - F_a) := by
    rw [Matrix.add_mul]
    abel
  calc ‖(K_tilde + δK) * Vᵀ - F_a‖
      = ‖δK * Vᵀ + (K_tilde * Vᵀ - F_a)‖ := by rw [hdecomp]
    _ ≤ ‖δK * Vᵀ‖ + ‖K_tilde * Vᵀ - F_a‖ := norm_add_le _ _
    _ = ‖K_tilde * Vᵀ - F_a‖ + ‖δK‖ := by
        rw [add_comm, frobeniusNorm_mul_transpose_of_hasOrthonormalCols δK hV]

end PositivityKLDefs

/-! ### Proposition 3.1: Row Separability of the $\mathbf{K}$-Correction QP -/

section RowSeparability

/-- Row-wise equivalence of the linear inequality constraint $-\delta\mathbf{K}\mathbf{V}^\top
\preceq \widetilde{\mathbf{K}}\mathbf{V}^\top \iff \forall i,\, -\mathbf{V}(\delta\mathbf{K}_i)^\top
\le \mathbf{b}_i^\top$ (Proposition 3.1, Eq. (3.4)). -/
theorem klRowSubproblemFeasible_iff {nx nv r : Type*} [Fintype r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) :
    IsPositivityKLFeasible K_tilde V δK ↔
      ∀ i : nx, IsQPFeasible (-V) ((K_tilde * Vᵀ) i) (δK i) := by
  simp only [IsPositivityKLFeasible, entrywiseLe_iff, isQPFeasible_iff, Matrix.neg_apply,
    Matrix.mul_apply, transpose_apply, mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  have hsum : (∑ k : r, δK i k * V j k) = ∑ k : r, V j k * δK i k :=
    Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hsum]

/-- Evaluation of the canonical QP objective `Optimization.qpObj (2 • 1) 0 x = ∑ k, x k ^ 2`. -/
theorem qpObj_two_eye_eq_norm_sq {r : Type*} [Fintype r] [DecidableEq r] (x : r → ℝ) :
    qpObj (2 • (1 : Matrix r r ℝ)) 0 x = ∑ k : r, x k ^ 2 := by
  rw [qpObj_zero_grad, smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
  have hhalf : (1 / 2 : ℝ) * (2 * ∑ k : r, x k * x k) = ∑ k : r, x k ^ 2 := by
    simp only [sq]; ring
  exact hhalf

/-- Row-wise decomposition of the squared Frobenius objective:
$\|\delta\mathbf{K}\|_F^2 =
  \sum_i \mathrm{qpObj}(2\mathbf{I}_r, \mathbf{0}, \delta\mathbf{K}_i)$. -/
theorem frobeniusNorm_sq_eq_sum_qpObj {nx r : Type*} [Fintype nx] [Fintype r] [DecidableEq r]
    (δK : Matrix nx r ℝ) :
    ‖δK‖ ^ 2 = ∑ i : nx, qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK i) := by
  rw [frobeniusNorm_sq_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (qpObj_two_eye_eq_norm_sq (δK i)).symm

/-- **Proposition 3.1 (Row Separability, Eq. (3.4))**: solving the matrix Frobenius-norm
optimization problem (Eq. (3.3)) is equivalent to solving the $N_x$ independent row-wise
quadratic programs `Optimization.IsQPPrimalOpt (2 • 1) 0 (-V) ((K_tilde * Vᵀ) i) (δK i)`. -/
theorem rowSeparability_opt_iff {nx nv r : Type*} [Fintype nx] [Fintype r] [DecidableEq r]
    (K_tilde : Matrix nx r ℝ) (V : Matrix nv r ℝ) (δK : Matrix nx r ℝ) :
    IsPositivityKLOpt K_tilde V δK ↔
      ∀ i : nx, IsQPPrimalOpt (2 • (1 : Matrix r r ℝ)) 0 (-V) ((K_tilde * Vᵀ) i) (δK i) := by
  constructor
  · rintro ⟨hfeas, hopt⟩ i
    refine ⟨(klRowSubproblemFeasible_iff K_tilde V δK).mp hfeas i, fun x hx ↦ ?_⟩
    classical
    let δK' : Matrix nx r ℝ := fun i' k ↦ if i' = i then x k else δK i' k
    have hfeas' : IsPositivityKLFeasible K_tilde V δK' := by
      rw [klRowSubproblemFeasible_iff]
      intro i'
      by_cases hi : i' = i
      · subst hi
        have hrow : δK' i' = x := funext fun k ↦ ite_eq_left rfl
        rw [hrow]
        exact hx
      · have hrow : δK' i' = δK i' := funext fun k ↦ ite_eq_right hi
        rw [hrow]
        exact (klRowSubproblemFeasible_iff K_tilde V δK).mp hfeas i'
    have hnorm := hopt δK' hfeas'
    have hsq : ‖δK‖ ^ 2 ≤ ‖δK'‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [frobeniusNorm_sq_eq_sum_qpObj, frobeniusNorm_sq_eq_sum_qpObj] at hsq
    have hsum_eq : (∑ i' : nx, qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK' i')) =
        (∑ i' : nx, qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK i')) -
          qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK i) +
          qpObj (2 • (1 : Matrix r r ℝ)) 0 x := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hi_eq : δK' i = x := funext fun k ↦ ite_eq_left rfl
      have herase : ∑ i' ∈ Finset.univ.erase i, qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK' i') =
          ∑ i' ∈ Finset.univ.erase i, qpObj (2 • (1 : Matrix r r ℝ)) 0 (δK i') := by
        refine Finset.sum_congr rfl fun i' hi' ↦ ?_
        have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
        have hrow : δK' i' = δK i' := funext fun k ↦ ite_eq_right hne
        rw [hrow]
      rw [hi_eq, herase]
      ring
    linarith
  · intro hrows
    refine ⟨(klRowSubproblemFeasible_iff K_tilde V δK).mpr fun i ↦ (hrows i).feasible, ?_⟩
    intro δK' hfeas'
    have hrows' := (klRowSubproblemFeasible_iff K_tilde V δK').mp hfeas'
    have hsq : ‖δK‖ ^ 2 ≤ ‖δK'‖ ^ 2 := by
      rw [frobeniusNorm_sq_eq_sum_qpObj, frobeniusNorm_sq_eq_sum_qpObj]
      exact Finset.sum_le_sum fun i _ ↦ (hrows i).le_of_feasible (hrows' i)
    nlinarith [norm_nonneg δK, norm_nonneg δK']

/-- Inactive-row shortcut (Section 3.2): when the $i$-th row $\mathbf{b}_i = (\widetilde{\mathbf{K}}
\mathbf{V}^\top)_i$ is already entrywise nonnegative ($\mathbf{b}_i \ge \mathbf{0}$), the zero
vector $\delta\mathbf{K}_i = \mathbf{0}$ is globally optimal for subproblem Eq. (3.4). -/
theorem rowSeparability_zero_row_opt {nv r : Type*} [Fintype r] [DecidableEq r]
    (V : Matrix nv r ℝ) {b : nv → ℝ} (hb : ∀ j : nv, 0 ≤ b j) :
    IsQPPrimalOpt (2 • (1 : Matrix r r ℝ)) 0 (-V) b 0 := by
  refine ⟨fun j ↦ by simp [hb j], fun x _ ↦ ?_⟩
  rw [qpObj_zero, qpObj_two_eye_eq_norm_sq]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k)

end RowSeparability

/-! ### KKT Conditions, Proposition 3.2 (Active-Set Sparsity), and Closed-Form Solution -/

section ActiveSetAndClosedForm

/-- Lagrangian function $\mathcal{L}(\mathbf{x}, \boldsymbol{\lambda}) =
\frac{1}{2}\mathbf{x}^\top\mathbf{Q}\mathbf{x} +
\boldsymbol{\lambda}^\top(\mathbf{A}\mathbf{x} - \mathbf{y})$ (Section 3.2). -/
@[nolint defsWithUnderscore]
noncomputable def qpLagrangian {m r : Type*} [Fintype m] [Fintype r]
    (Q : Matrix r r ℝ) (A : Matrix m r ℝ) (y : m → ℝ) (x : r → ℝ) (lam : m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + lam ⬝ᵥ (A *ᵥ x - y)

lemma qpLagrangian_def {m r : Type*} [Fintype m] [Fintype r]
    (Q : Matrix r r ℝ) (A : Matrix m r ℝ) (y : m → ℝ) (x : r → ℝ) (lam : m → ℝ) :
    qpLagrangian Q A y x lam =
      (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + lam ⬝ᵥ (A *ᵥ x - y) := by rfl

/-- Set of strictly active constraint indices $\{j \mid \lambda_j > 0\}$ (Section 3.2). -/
@[nolint defsWithUnderscore]
def strictlyActiveSet {m : Type*} (lam : m → ℝ) : Set m :=
  {j : m | 0 < lam j}

lemma strictlyActiveSet_def {m : Type*} (lam : m → ℝ) :
    strictlyActiveSet lam = {j : m | 0 < lam j} := by rfl

/-- Complementary slackness implies every strictly active constraint ($\lambda_j > 0$) holds
with equality $(\mathbf{A}\mathbf{x}^\star)_j = y_j$ at a KKT point. -/
theorem strictlyActiveSet_subset_eq {m r : Type*} [Fintype m] [Fintype r]
    {Q : Matrix r r ℝ} {A : Matrix m r ℝ} {y : m → ℝ} {xStar : r → ℝ} {lam : m → ℝ}
    (hkkt : IsQPKKT Q 0 A y xStar lam) {j : m} (hj : j ∈ strictlyActiveSet lam) :
    (A *ᵥ xStar) j = y j := by
  have hcomp := hkkt.comp_slack j
  rcases mul_eq_zero.mp hcomp with hlam | hact
  · linarith [show (0 : ℝ) < lam j from hj]
  · exact sub_eq_zero.mp hact

/-- KKT stationarity formula for $\mathbf{Q} = 2\mathbf{I}_r$ and $\mathbf{c} = \mathbf{0}$:
$\mathbf{x}^\star = -\frac{1}{2}\mathbf{A}^\top \boldsymbol{\lambda}$ (Proposition 3.2 proof). -/
theorem kkt_opt_eq_neg_half_transpose_mulVec {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {A : Matrix m r ℝ} {y : m → ℝ} {xStar : r → ℝ} {lam : m → ℝ}
    (hkkt : IsQPKKT (2 • (1 : Matrix r r ℝ)) 0 A y xStar lam) :
    xStar = -(1 / 2 : ℝ) • (Aᵀ *ᵥ lam) := by
  have hstat := hkkt.stationarity
  ext k
  have hk := congr_fun hstat k
  simp only [Pi.add_apply, Pi.zero_apply, smul_mulVec, one_mulVec, Pi.smul_apply,
    smul_eq_mul] at hk ⊢
  have h2 : (2 : ℕ) • xStar k = 2 * xStar k := nsmul_eq_mul 2 (xStar k)
  rw [h2] at hk
  linarith

/-- Span inclusion (Proposition 3.2 proof): $\mathbf{x}^\star$ lies in the linear span of the
strictly active rows $\{\mathbf{A}_{j,\cdot} \mid \lambda_j > 0\}$ in $\mathbb{R}^r$. -/
theorem kkt_opt_mem_span_strictlyActive {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {A : Matrix m r ℝ} {y : m → ℝ} {xStar : r → ℝ} {lam : m → ℝ}
    (hkkt : IsQPKKT (2 • (1 : Matrix r r ℝ)) 0 A y xStar lam) :
    xStar ∈ Submodule.span ℝ (A '' strictlyActiveSet lam) := by
  have hx := kkt_opt_eq_neg_half_transpose_mulVec hkkt
  have hsum : xStar = ∑ j ∈ Finset.univ.filter (fun j : m ↦ 0 < lam j),
      (-(1 / 2 : ℝ) * lam j) • A j := by
    ext k
    have hk := congr_fun hx k
    simp only [Pi.smul_apply, mulVec, dotProduct, transpose_apply,
      smul_eq_mul, Finset.sum_apply] at hk ⊢
    rw [hk, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : 0 < lam j
    · simp only [hj, ↓reduceIte]
      ring
    · have hlam0 : lam j = 0 := le_antisymm (le_of_not_gt hj) (hkkt.lam_nonneg j)
      rw [hlam0]
      simp
  rw [hsum]
  refine Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨j, ?_, rfl⟩
  simpa [strictlyActiveSet, Finset.mem_filter] using hj

/-- **Proposition 3.2 (Active-Set Sparsity, non-degenerate form)**: under linear independence of
the strictly active constraint rows $\{\mathbf{A}_{j,\cdot} \mid \lambda_j > 0\}$ in
$\mathbb{R}^r$, at most $r$ constraints are strictly active at the KKT optimum. -/
theorem activeSet_sparsity_of_linearIndependent {m r : Type*} [Fintype r]
    {A : Matrix m r ℝ} {lam : m → ℝ} [Fintype (strictlyActiveSet lam)]
    (hli : LinearIndependent ℝ (fun j : strictlyActiveSet lam ↦ A j)) :
    Fintype.card (strictlyActiveSet lam) ≤ Fintype.card r := by
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi] using hle

/-- Positive definiteness of the active Gram matrix
$\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top$ when the active rows
$\mathbf{A}_{\mathcal{S}}$ are linearly independent in $\mathbb{R}^r$. -/
theorem gramMatrix_posDef_of_linearIndependent_rows {S r : Type*} [Finite S] [Fintype r]
    {A_S : Matrix S r ℝ} (hli : LinearIndependent ℝ A_S) :
    (A_S * A_Sᵀ).PosDef := by
  cases nonempty_fintype S
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu ↦ ?_
  · ext i j
    simp [Matrix.conjTranspose, Matrix.mul_apply]
  · have hquad : star u ⬝ᵥ ((A_S * A_Sᵀ) *ᵥ u) = ∑ k : r, (∑ i : S, u i * A_S i k) ^ 2 := by
      simp only [star_trivial, dotProduct, mulVec, Matrix.mul_apply, transpose_apply,
        Finset.mul_sum, Finset.sum_mul, sq]
      have hswap1 : ∀ i : S,
          (∑ j : S, ∑ k : r, u i * (A_S i k * A_S j k * u j)) =
            ∑ k : r, ∑ j : S, u i * (A_S i k * A_S j k * u j) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [hswap1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    have hvec_ne : (∑ i : S, u i • A_S i) ≠ 0 := by
      intro hzero
      have hcomb := Fintype.linearIndependent_iff.mp hli u hzero
      exact hu (funext hcomb)
    obtain ⟨k, hk⟩ : ∃ k : r, (∑ i : S, u i • A_S i) k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hvec_ne (funext hall)
    have hk_sum : ∑ i : S, u i * A_S i k ≠ 0 := by
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hk
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨k, Finset.mem_univ k, sq_pos_of_ne_zero hk_sum⟩

/-- Closed-form equality-constrained dual multiplier
$\boldsymbol{\mu}^\star =
  -2(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$
(Eq. (3.7)). -/
@[nolint defsWithUnderscore]
noncomputable def closedFormDual {S r : Type*} [Fintype S] [Fintype r] [DecidableEq S]
    (A_S : Matrix S r ℝ) (y_S : S → ℝ) : S → ℝ :=
  (-2 : ℝ) • ((A_S * A_Sᵀ)⁻¹ *ᵥ y_S)

lemma closedFormDual_def {S r : Type*} [Fintype S] [Fintype r] [DecidableEq S]
    (A_S : Matrix S r ℝ) (y_S : S → ℝ) :
    closedFormDual A_S y_S = (-2 : ℝ) • ((A_S * A_Sᵀ)⁻¹ *ᵥ y_S) := by rfl

/-- Closed-form equality-constrained primal step
$\delta\mathbf{K}^\star = -\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top \boldsymbol{\mu}^\star =
  \mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}
  \mathbf{y}_{\mathcal{S}}$ (Eq. (3.7), where $\mathbf{A} = -\mathbf{V}$; sign repaired from
Eq. (3.7) in `vlasov.tex:371` to satisfy KKT stationarity — see `README.md#formalization-notes`). -/
@[nolint defsWithUnderscore]
noncomputable def closedFormPrimal {S r : Type*} [Fintype S] [Fintype r] [DecidableEq S]
    (A_S : Matrix S r ℝ) (y_S : S → ℝ) : r → ℝ :=
  -(1 / 2 : ℝ) • (A_Sᵀ *ᵥ closedFormDual A_S y_S)

lemma closedFormPrimal_def {S r : Type*} [Fintype S] [Fintype r] [DecidableEq S]
    (A_S : Matrix S r ℝ) (y_S : S → ℝ) :
    closedFormPrimal A_S y_S = -(1 / 2 : ℝ) • (A_Sᵀ *ᵥ closedFormDual A_S y_S) := by rfl

/-- Formula identity $\delta\mathbf{K}^\star = \mathbf{A}_{\mathcal{S}}^\top
(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$
(Eq. (3.7)). -/
theorem closedFormPrimal_eq {S r : Type*} [Fintype S] [Fintype r] [DecidableEq S]
    (A_S : Matrix S r ℝ) (y_S : S → ℝ) :
    closedFormPrimal A_S y_S = A_Sᵀ *ᵥ ((A_S * A_Sᵀ)⁻¹ *ᵥ y_S) := by
  rw [closedFormPrimal, closedFormDual, mulVec_smul, smul_smul]
  norm_num

/-- Equality-constrained primal-dual verification (Eq. (3.7)): when $\mathbf{A}_{\mathcal{S}}$
has linearly independent rows,
$\mathbf{x}^\star = \mathrm{closedFormPrimal}(\mathbf{A}_{\mathcal{S}}, \mathbf{y}_{\mathcal{S}})$
and $\boldsymbol{\mu}^\star = \mathrm{closedFormDual}(\mathbf{A}_{\mathcal{S}},
\mathbf{y}_{\mathcal{S}})$ satisfy stationarity $2\mathbf{x}^\star + \mathbf{A}_{\mathcal{S}}^\top
\boldsymbol{\mu}^\star = \mathbf{0}$ and active equality $\mathbf{A}_{\mathcal{S}}\mathbf{x}^\star
= \mathbf{y}_{\mathcal{S}}$. -/
theorem closedFormPrimalDual_stationarity_and_feasible {S r : Type*} [Fintype S] [Fintype r]
    [DecidableEq S] [DecidableEq r] {A_S : Matrix S r ℝ}
    (hli : LinearIndependent ℝ A_S) (y_S : S → ℝ) :
    (2 • (1 : Matrix r r ℝ)) *ᵥ closedFormPrimal A_S y_S +
      A_Sᵀ *ᵥ closedFormDual A_S y_S = 0 ∧
    A_S *ᵥ closedFormPrimal A_S y_S = y_S := by
  have hpd := gramMatrix_posDef_of_linearIndependent_rows hli
  have hinv : (A_S * A_Sᵀ) * (A_S * A_Sᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hpd.isUnit)
  constructor
  · rw [closedFormPrimal, smul_mulVec, one_mulVec, ← Nat.cast_smul_eq_nsmul ℝ 2, smul_smul]
    norm_num
  · rw [closedFormPrimal_eq, mulVec_mulVec, mulVec_mulVec, hinv, one_mulVec]

/-- Full KKT and global optimality certificate from the closed-form active-set solution
(Eq. (3.7)): if $\boldsymbol{\mu}^\star \ge \mathbf{0}$ and $\mathbf{A}\mathbf{x}^\star \le
\mathbf{y}$, then extending $\boldsymbol{\mu}^\star$ by zero outside $\mathcal{S}$ satisfies
`Optimization.IsQPKKT` and yields global primal optimality `Optimization.IsQPPrimalOpt`. -/
theorem closedFormPrimalDual_isQPKKT {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq m] [DecidableEq r] {A : Matrix m r ℝ} {y : m → ℝ}
    {S : Set m} [Fintype S] [DecidablePred (· ∈ S)]
    (hli : LinearIndependent ℝ (A.submatrix (Subtype.val : S → m) id))
    (hdual : ∀ s : S, 0 ≤ closedFormDual (A.submatrix Subtype.val id) (fun s : S ↦ y s.1) s)
    (hfeas : IsQPFeasible A y (closedFormPrimal (A.submatrix Subtype.val id) (fun s : S ↦ y s.1))) :
    let xStar := closedFormPrimal (A.submatrix Subtype.val id) (fun s : S ↦ y s.1)
    let lam : m → ℝ := fun j ↦ if hj : j ∈ S then
      closedFormDual (A.submatrix Subtype.val id) (fun s : S ↦ y s.1) ⟨j, hj⟩ else 0
    IsQPKKT (2 • (1 : Matrix r r ℝ)) 0 A y xStar lam ∧
      IsQPPrimalOpt (2 • (1 : Matrix r r ℝ)) 0 A y xStar := by
  intro xStar lam
  let A_S : Matrix S r ℝ := A.submatrix Subtype.val id
  let y_S : S → ℝ := fun s : S ↦ y s.1
  obtain ⟨hstat_S, heq_S⟩ := closedFormPrimalDual_stationarity_and_feasible hli y_S
  have hlam_sum : Aᵀ *ᵥ lam = A_Sᵀ *ᵥ closedFormDual A_S y_S := by
    ext k
    simp only [mulVec, dotProduct, transpose_apply, lam, A_S, submatrix_apply, id_eq]
    have hsub : (∑ j ∈ Finset.univ.filter (· ∈ S),
          A j k * if hj : j ∈ S then closedFormDual A_S y_S ⟨j, hj⟩ else 0) =
        ∑ s : S, A s.1 k * closedFormDual A_S y_S s := by
      refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : S))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ _ j₂ _ h ↦ congrArg Subtype.val h)
        (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩)
        (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
    rw [← hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rfl
    · simp
  have hkkt : IsQPKKT (2 • (1 : Matrix r r ℝ)) 0 A y xStar lam := by
    refine ⟨hfeas, ?_, ?_, ?_⟩
    · intro j
      dsimp only [lam]
      split_ifs with hj
      · exact hdual ⟨j, hj⟩
      · exact le_rfl
    · intro j
      dsimp only [lam]
      split_ifs with hj
      · have heq_j : (A *ᵥ xStar) j = y j := by
          have hs := congr_fun heq_S ⟨j, hj⟩
          simpa [A_S, y_S, mulVec, dotProduct] using hs
        simp [heq_j]
      · simp
    · rw [zero_add, hlam_sum]
      exact hstat_S
  have hpsd : (2 • (1 : Matrix r r ℝ)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_nsmul, Matrix.isHermitian_one]
    · rw [smul_mulVec, one_mulVec, dotProduct_smul, nsmul_eq_mul, dotProduct]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k))
  exact ⟨hkkt, isQPPrimalOpt_of_isQPKKT hpsd hkkt⟩

end ActiveSetAndClosedForm

/-! ### Algorithm 2 (`PP-KL`) Structure-Preserving Invariant -/

section AlgorithmPPKL

/-- Step relation of Algorithm 2 (Section 3.3): given post-BUG factors
$(\widetilde{\mathbf{X}}, \widetilde{\mathbf{S}}, \widetilde{\mathbf{V}})$ with orthonormal columns,
either a feasible $\mathbf{K}$-correction $\mathbf{K} = \widetilde{\mathbf{X}}
\widetilde{\mathbf{S}} + \delta\mathbf{K}$ is QR-factored as $\mathbf{K} = \mathbf{X}^{m+1}
\mathbf{S}^{m+1}$ with $\mathbf{V}^{m+1} = \widetilde{\mathbf{V}}$, or a feasible
$\mathbf{L}$-correction $\mathbf{L} = \widetilde{\mathbf{V}}\widetilde{\mathbf{S}}^\top +
\delta\mathbf{L}$ is QR-factored as $\mathbf{L} = \mathbf{V}^{m+1}(\mathbf{S}^{m+1})^\top$
with $\mathbf{X}^{m+1} = \widetilde{\mathbf{X}}$. -/
@[nolint defsWithUnderscore]
def IsPPKLStep {nx nv r : Type*} [Fintype nx] [Fintype nv] [Fintype r] [DecidableEq r]
    (X_tilde : Matrix nx r ℝ) (S_tilde : Matrix r r ℝ) (V_tilde : Matrix nv r ℝ)
    (X_next : Matrix nx r ℝ) (S_next : Matrix r r ℝ) (V_next : Matrix nv r ℝ) : Prop :=
  (∃ δK : Matrix nx r ℝ,
    IsPositivityKLFeasible (factorK X_tilde S_tilde) V_tilde δK ∧
    factorK X_tilde S_tilde + δK = X_next * S_next ∧
    HasOrthonormalCols X_next ∧
    V_next = V_tilde) ∨
  (∃ δL : Matrix nv r ℝ,
    IsPositivityLFeasible (factorL V_tilde S_tilde) X_tilde δL ∧
    factorL V_tilde S_tilde + δL = V_next * S_nextᵀ ∧
    HasOrthonormalCols V_next ∧
    X_next = X_tilde)

theorem isPPKLStep_iff {nx nv r : Type*} [Fintype nx] [Fintype nv] [Fintype r] [DecidableEq r]
    {X_tilde : Matrix nx r ℝ} {S_tilde : Matrix r r ℝ} {V_tilde : Matrix nv r ℝ}
    {X_next : Matrix nx r ℝ} {S_next : Matrix r r ℝ} {V_next : Matrix nv r ℝ} :
    IsPPKLStep X_tilde S_tilde V_tilde X_next S_next V_next ↔
      (∃ δK : Matrix nx r ℝ,
        IsPositivityKLFeasible (factorK X_tilde S_tilde) V_tilde δK ∧
        factorK X_tilde S_tilde + δK = X_next * S_next ∧
        HasOrthonormalCols X_next ∧
        V_next = V_tilde) ∨
      (∃ δL : Matrix nv r ℝ,
        IsPositivityLFeasible (factorL V_tilde S_tilde) X_tilde δL ∧
        factorL V_tilde S_tilde + δL = V_next * S_nextᵀ ∧
        HasOrthonormalCols V_next ∧
        X_next = X_tilde) := by
  exact Iff.rfl

/-- **Structure preservation of Algorithm 2 (Section 3.3)**: if the input factors
$\widetilde{\mathbf{X}}, \widetilde{\mathbf{V}}$ have orthonormal columns and either the
$\mathbf{K}$- or $\mathbf{L}$-correction is feasible, then the updated state
$(\mathbf{X}^{m+1}, \mathbf{S}^{m+1}, \mathbf{V}^{m+1})$ preserves column orthonormality and
satisfies entrywise nonnegativity
$\mathbf{F}^{m+1} = \mathbf{X}^{m+1}\mathbf{S}^{m+1}(\mathbf{V}^{m+1})^\top \succeq \mathbf{0}$.
-/
theorem ppklStep_preserves_positivity_and_orthonormal {nx nv r : Type*}
    [Fintype nx] [Fintype nv] [Fintype r] [DecidableEq r]
    {X_tilde : Matrix nx r ℝ} {S_tilde : Matrix r r ℝ} {V_tilde : Matrix nv r ℝ}
    (hX_tilde : HasOrthonormalCols X_tilde) (hV_tilde : HasOrthonormalCols V_tilde)
    {X_next : Matrix nx r ℝ} {S_next : Matrix r r ℝ} {V_next : Matrix nv r ℝ}
    (hstep : IsPPKLStep X_tilde S_tilde V_tilde X_next S_next V_next) :
    HasOrthonormalCols X_next ∧ HasOrthonormalCols V_next ∧
      EntrywiseNonneg (lowRankMatrix X_next S_next V_next) := by
  rcases hstep with ⟨δK, hfeas, hqr, hX_next, rfl⟩ | ⟨δL, hfeas, hqr, hV_next, rfl⟩
  · refine ⟨hX_next, hV_tilde, ?_⟩
    rw [lowRankMatrix_def, ← hqr]
    exact (isPositivityKLFeasible_iff_entrywiseNonneg _ _ _).mp hfeas
  · refine ⟨hX_tilde, hV_next, ?_⟩
    rw [lowRankMatrix_def, Matrix.mul_assoc, ← transpose_transpose S_next, ← transpose_mul, ← hqr]
    exact (isPositivityLFeasible_iff_entrywiseNonneg _ _ _).mp hfeas

end AlgorithmPPKL

end Papers.arxiv_2606_31662
