module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang Phi Dung, Duong Khanh Ly, "Minimizing
   cumulative infections in SIS epidemic models over networks via an edge deletion algorithm",
   arXiv:2606.30142 (v1), https://arxiv.org/abs/2606.30142. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30142.Supermodularity

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples and Joint Intended-Domain Non-Vacuity Witness

Constructs concrete strongly connected subcritical D-SIS network instances for Hoang Phi Dung and
Duong Khanh Ly, *"Minimizing cumulative infections in SIS epidemic models over networks via an
edge deletion algorithm"* (`arXiv:2606.30142v2`):

1. **Theorem 2 counterexamples on $K_2$ (`Fin 2`) and $K_3$ (`Fin 3`)**:
   - `exists_counterexample_sigmaPrime_gt_sigmaHat`: strictly interior initial state
     $\mathbf{x}(0) = (1/2, 1/2)^T \in (0, 1)^2$ satisfying Assumptions 1–3 and
     $\rho(\mathbf{M}_{-\emptyset}) = 3/5 < 1$, where
     $\hat{\sigma}(\emptyset) = 1/4 < 9/20 = \sigma'(\emptyset, 1) \le \sigma'(\emptyset, \infty)$,
     refuting the unguarded two-sided bound $\sigma'(P) \le \hat{\sigma}(P)$ under both finite-
     and infinite-horizon readings while $\sigma(\emptyset) \le \hat{\sigma}(\emptyset)$ holds.
   - `exists_counterexample_sigma_gt_sigmaPrime_finite`: initial state
     $\mathbf{x}(0) = (1/2, 0)^T \in [0, 1]^2$ on $K_2$, where at horizon $t = 0$,
     $\sigma'(\emptyset, 0) = 0 < 1/20 \le \sigma(\emptyset)$, illustrating why finite-$t$
     cumulative variation bounds $\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1$ rather than $\sigma(P)$.
   - `exists_counterexample_sigma_gt_sigmaPrime_pos_horizon`: strictly interior initial state
     $\mathbf{x}(0) = (1/2, 1/100, 1/100)^T \in (0, 1)^3$ on a symmetric 3-vertex path network
     inside $K_3$, where at positive horizon $t = 1$,
     $\sigma'(\emptyset, 1) = 247/2000 < 127/1000 \le \sigma(\emptyset) \le
     \hat{\sigma}(\emptyset)$.
2. **Joint intended-domain non-vacuity witness on $K_3$ (`Fin 3`)**:
   - `exists_intended_domain_dsis_witness`: strongly connected 3-vertex complete network $K_3$
     with strictly interior $\mathbf{x}(0) = (1/2, 1/2, 1/2)^T \in (0, 1)^3$, candidate set
     $Q = \{s(0, 1), s(1, 2)\}$, and budget $k = 1 < |Q|$, simultaneously witnessing
     `IsAdmissibleDSIS`, `k3B.IsIrreducible`, $\rho(\mathbf{M}) = 7/10 < 1$, asymptotic stability,
     $\sigma(\emptyset) \le \hat{\sigma}(\emptyset) = 1$, strict supermodularity
     ($29/92 < 40/92$), and strict greedy surrogate reduction ($13/23 < 1$).

## Main declarations

* `Papers.arxiv_2606_30142.k2B`, `Papers.arxiv_2606_30142.k2D`,
  `Papers.arxiv_2606_30142.k2_isAdmissibleDSIS`, `Papers.arxiv_2606_30142.k2B_isIrreducible`,
  `Papers.arxiv_2606_30142.k2_perronRoot_transitionMatrix`
* `Papers.arxiv_2606_30142.exists_counterexample_sigmaPrime_gt_sigmaHat`,
  `Papers.arxiv_2606_30142.exists_counterexample_sigma_gt_sigmaPrime_finite`,
  `Papers.arxiv_2606_30142.exists_counterexample_sigma_gt_sigmaPrime_pos_horizon`
* `Papers.arxiv_2606_30142.k3B`, `Papers.arxiv_2606_30142.k3D`,
  `Papers.arxiv_2606_30142.k3_isAdmissibleDSIS`, `Papers.arxiv_2606_30142.k3B_isIrreducible`,
  `Papers.arxiv_2606_30142.k3_perronRoot_transitionMatrix`,
  `Papers.arxiv_2606_30142.exists_intended_domain_dsis_witness`

## Source correspondence

* `ICMEET2026_Eng.tex`: Theorem 1,
  Theorem 2, Proposition 1, and Algorithm 1. See `## Formalization Notes` in
  `Papers/arxiv_2606_30142/README.md`.
-/

public section

namespace Papers.arxiv_2606_30142

open Filter
open scoped Matrix BigOperators Topology

/-! ### 1. Theorem 2 Counterexamples on $K_2$ and $K_3$ -/

section K2Counterexamples

/-- Concrete infection rate matrix on the complete 2-node graph $K_2$ (`Fin 2`) with off-diagonal
rate $1/10$ and zero diagonal. -/
noncomputable def k2B : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(0 : ℝ), 1 / 10], ![1 / 10, 0]]

/-- Definitional expansion of `k2B`. -/
theorem k2B_def : k2B = Matrix.of ![![(0 : ℝ), 1 / 10], ![1 / 10, 0]] := by rfl

/-- Concrete healing rate vector $D_i = 1/2$ on $K_2$ (`Fin 2`). -/
noncomputable def k2D : Fin 2 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `k2D`. -/
theorem k2D_def : k2D = fun _ ↦ 1 / 2 := by rfl

/-- The $K_2$ parameter instance `(G = ⊤, h = 1, D = 1/2, B = k2B)` satisfies `IsAdmissibleDSIS`
(Assumptions 1 and 2). -/
theorem k2_isAdmissibleDSIS :
    IsAdmissibleDSIS (⊤ : SimpleGraph (Fin 2)) 1 k2D k2B := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hadj
    fin_cases i <;> fin_cases j <;> simp [k2B] at hadj ⊢
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [k2B]
  · intro i
    norm_num [k2D]
  · intro i
    norm_num [k2D]
  · intro i
    fin_cases i <;>
      simp [k2B, Fin.sum_univ_two] <;> norm_num

/-- The infection matrix `k2B` on $K_2$ is symmetric (`k2B.IsSymm`). -/
theorem k2B_isSymm : k2B.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [k2B]

/-- The infection matrix `k2B` on $K_2$ satisfies Assumption 3 (`k2B.IsIrreducible`). -/
theorem k2B_isIrreducible : k2B.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos k2_isAdmissibleDSIS.B_nonneg]
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨2, by omega, ?_⟩
    simp [k2B, sq, Matrix.mul_apply, Fin.sum_univ_two]
  · refine ⟨1, by omega, ?_⟩
    simp [k2B]
  · refine ⟨1, by omega, ?_⟩
    simp [k2B]
  · refine ⟨2, by omega, ?_⟩
    simp [k2B, sq, Matrix.mul_apply, Fin.sum_univ_two]

/-- The transition matrix $\mathbf{M} = \mathbf{I} - \mathbf{D} + \mathbf{B}$ on $K_2$ has exact
Perron root $\rho(\mathbf{M}) = 3/5 < 1$. -/
theorem k2_perronRoot_transitionMatrix :
    Matrix.perronRoot (transitionMatrix 1 k2D k2B) = 3 / 5 ∧
      Matrix.perronRoot (transitionMatrix 1 k2D k2B) < 1 := by
  have hirr := transitionMatrix_isIrreducible k2_isAdmissibleDSIS k2B_isIrreducible
  have heig : transitionMatrix 1 k2D k2B *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (3 / 5 : ℝ) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;>
      simp [transitionMatrix_apply, k2D, k2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      norm_num
  have hρ : Matrix.perronRoot (transitionMatrix 1 k2D k2B) = 3 / 5 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num) (fun _ ↦ zero_lt_one) heig
  exact ⟨hρ, by linarith⟩

/-- **Strictly interior counterexample to $\sigma'(P, t) \le \hat{\sigma}(P)$ and
$\sigma'(P, \infty) \le \hat{\sigma}(P)$ in Theorem 2** (see `## Formalization Notes` in
`Papers/arxiv_2606_30142/README.md`): on the connected graph $G = K_2$ (`Fin 2`) with $h = 1$,
$D = (1/2, 1/2)$, $B_{01} = B_{10} = 1/10$, $P = \emptyset$, and strictly interior initial state
$\mathbf{x}(0) = (1/2, 1/2)^T \in (0, 1)^2$, Assumptions 1, 2, 3 and
$\rho(\mathbf{M}_{-\emptyset}) = 3/5 < 1$ all hold, yet at $t = 1$:
$$\hat{\sigma}(\emptyset) = \frac{1}{4} < \frac{9}{20} = \sigma'(\emptyset, 1)
  \le \sigma'(\emptyset, \infty),$$
whereas the headline bound $\sigma(\emptyset) \le \hat{\sigma}(\emptyset)$ holds. -/
theorem exists_counterexample_sigmaPrime_gt_sigmaHat :
    let G : SimpleGraph (Fin 2) := ⊤
    let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
    IsAdmissibleDSIS G 1 k2D k2B ∧
      k2B.IsIrreducible ∧
      Matrix.perronRoot (deletedTransitionMatrix 1 k2D k2B ∅) < 1 ∧
      (∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      sigmaHat 1 k2D k2B x₀ ∅ = 1 / 4 ∧
      sigmaPrime 1 k2D k2B x₀ ∅ 1 = 9 / 20 ∧
      sigmaHat 1 k2D k2B x₀ ∅ < sigmaPrime 1 k2D k2B x₀ ∅ 1 ∧
      sigmaHat 1 k2D k2B x₀ ∅ < sigmaPrimeInf 1 k2D k2B x₀ ∅ ∧
      sigma 1 k2D k2B x₀ ∅ ≤ sigmaHat 1 k2D k2B x₀ ∅ := by
  intro G x₀
  have hρ0 : Matrix.perronRoot (deletedTransitionMatrix 1 k2D k2B ∅) < 1 := by
    rw [deletedTransitionMatrix_empty]
    exact k2_perronRoot_transitionMatrix.2
  have hx₀_ioo : ∀ i : Fin 2, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
    simp only [Set.mem_Ioo, x₀]; constructor <;> norm_num
  have hx₀ : ∀ i : Fin 2, x₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Set.Ioo_subset_Icc_self (hx₀_ioo i)
  have hM_sub : (1 - deletedTransitionMatrix 1 k2D k2B ∅) *ᵥ (fun _ : Fin 2 ↦ (5 / 4 : ℝ)) =
      x₀ := by
    ext i
    fin_cases i <;>
      simp [deletedTransitionMatrix_empty, transitionMatrix_apply, k2D, k2B, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, x₀] <;>
      norm_num
  have hinv_x₀ : (1 - deletedTransitionMatrix 1 k2D k2B ∅)⁻¹ *ᵥ x₀ =
      fun _ : Fin 2 ↦ (5 / 4 : ℝ) := by
    have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ0
    rw [← hM_sub, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hhat : sigmaHat 1 k2D k2B x₀ ∅ = 1 / 4 := by
    rw [sigmaHat_eq_sum_mulVec, ← Matrix.mulVec_mulVec, hinv_x₀]
    simp [deleteEdgesB_empty, k2B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hprime : sigmaPrime 1 k2D k2B x₀ ∅ 1 = 9 / 20 := by
    simp [sigmaPrime_def, l1Norm_def, deletedTrajectory_def, dsisTrajectory_def, dsisStep_apply,
      deleteEdgesB_empty, k2D, k2B, Fin.sum_univ_two, x₀]
    norm_num
  have hinf_ge : sigmaPrime 1 k2D k2B x₀ ∅ 1 ≤ sigmaPrimeInf 1 k2D k2B x₀ ∅ :=
    sigmaPrime_le_sigmaPrimeInf k2_isAdmissibleDSIS ∅ hρ0 hx₀ 1
  exact ⟨k2_isAdmissibleDSIS, k2B_isIrreducible, hρ0, hx₀_ioo, hhat, hprime, by linarith,
    by linarith, sigma_le_sigmaHat k2_isAdmissibleDSIS ∅ hρ0 hx₀⟩

/-- **Finite-horizon counterexample to $\sigma(P) \le \sigma'(P, t)$ in Theorem 2** (see
`## Formalization Notes` in `Papers/arxiv_2606_30142/README.md`): on $K_2$ with
$\mathbf{x}(0) = (1/2, 0)^T \in [0, 1]^2$, node 1 increases from $0$ to $1/20$ at step $t = 1$,
so at horizon $t = 0$:
$$\sigma'(\emptyset, 0) = 0 < \frac{1}{20} \le \sigma(\emptyset),$$
showing why finite-$t$ cumulative variation bounds $\|\mathbf{x}_P(t) - \mathbf{x}(0)\|_1$ rather
than the peak variation $\sigma(P) = \|\mathbf{x}^* - \mathbf{x}(0)\|_1$ (which is instead bounded
by the infinite-horizon total $\sigma'(P, \infty)$). -/
theorem exists_counterexample_sigma_gt_sigmaPrime_finite :
    let G : SimpleGraph (Fin 2) := ⊤
    let x₀ : Fin 2 → ℝ := ![1 / 2, 0]
    IsAdmissibleDSIS G 1 k2D k2B ∧
      k2B.IsIrreducible ∧
      Matrix.perronRoot (deletedTransitionMatrix 1 k2D k2B ∅) < 1 ∧
      (∀ i, x₀ i ∈ Set.Icc (0 : ℝ) 1) ∧
      sigmaPrime 1 k2D k2B x₀ ∅ 0 = 0 ∧
      (1 / 20 : ℝ) ≤ sigma 1 k2D k2B x₀ ∅ ∧
      sigmaPrime 1 k2D k2B x₀ ∅ 0 < sigma 1 k2D k2B x₀ ∅ := by
  intro G x₀
  have hρ0 : Matrix.perronRoot (deletedTransitionMatrix 1 k2D k2B ∅) < 1 := by
    rw [deletedTransitionMatrix_empty]
    exact k2_perronRoot_transitionMatrix.2
  have hx₀ : ∀ i : Fin 2, x₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i
    · simp only [Set.mem_Icc, x₀]; constructor <;> norm_num
    · simp only [Set.mem_Icc, x₀]; constructor <;> norm_num
  have hstep1 : deletedTrajectory 1 k2D k2B ∅ x₀ 1 1 = 1 / 20 := by
    simp [deletedTrajectory_def, dsisTrajectory_def, dsisStep_apply, deleteEdgesB_empty,
      k2D, k2B, Fin.sum_univ_two, x₀]
    norm_num
  have hpeak1 : (1 / 20 : ℝ) ≤ peakInfectionVector 1 k2D k2B ∅ x₀ 1 := by
    rw [← hstep1]
    exact deletedTrajectory_le_peakInfectionVector k2_isAdmissibleDSIS ∅ hx₀ 1 1
  have hsigma : (1 / 20 : ℝ) ≤ sigma 1 k2D k2B x₀ ∅ := by
    rw [sigma_eq_sum_sub k2_isAdmissibleDSIS hx₀ ∅, Fin.sum_univ_two]
    have h0 : 0 ≤ peakInfectionVector 1 k2D k2B ∅ x₀ 0 - x₀ 0 :=
      sub_nonneg.mpr (init_le_peakInfectionVector k2_isAdmissibleDSIS ∅ hx₀ 0).1
    have hx1 : x₀ 1 = 0 := rfl
    linarith
  have hprime0 : sigmaPrime 1 k2D k2B x₀ ∅ 0 = 0 := by simp [sigmaPrime_def]
  exact ⟨k2_isAdmissibleDSIS, k2B_isIrreducible, hρ0, hx₀, hprime0, hsigma, by linarith⟩

/-- **Strictly interior positive-horizon ($t = 1$) counterexample to $\sigma(P) \le \sigma'(P, t)$
in Theorem 2** (see `## Formalization Notes` in `Papers/arxiv_2606_30142/README.md`): on $K_3$
(`Fin 3`) with symmetric undirected path transmission rates $B_{01} = B_{10} = 3/20$ and
$B_{12} = B_{21} = 4/5$ (irreducible), healing rates $D = (1/10, 19/20, 19/20)$, $h = 1$,
$P = \emptyset$, and strictly interior initial state
$\mathbf{x}(0) = (1/2, 1/100, 1/100)^T \in (0, 1)^3$, Assumptions 1, 2, 3,
symmetry $\mathbf{B}^T = \mathbf{B}$, and $\rho(\mathbf{M}_{-\emptyset}) < 1$ all hold, yet at the
positive horizon $t = 1$:
$$\sigma'(\emptyset, 1) = \frac{247}{2000} < \frac{127}{1000} \le \sigma(\emptyset),$$
while the headline bound $\sigma(\emptyset) \le \hat{\sigma}(\emptyset)$ holds. -/
theorem exists_counterexample_sigma_gt_sigmaPrime_pos_horizon :
    let G : SimpleGraph (Fin 3) := ⊤
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![(0 : ℝ), 3 / 20, 0], ![3 / 20, 0, 4 / 5], ![0, 4 / 5, 0]]
    let D : Fin 3 → ℝ := ![1 / 10, 19 / 20, 19 / 20]
    let x₀ : Fin 3 → ℝ := ![1 / 2, 1 / 100, 1 / 100]
    IsAdmissibleDSIS G 1 D B ∧
      B.IsSymm ∧
      B.IsIrreducible ∧
      Matrix.perronRoot (deletedTransitionMatrix 1 D B ∅) < 1 ∧
      (∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      sigmaPrime 1 D B x₀ ∅ 1 < sigma 1 D B x₀ ∅ ∧
      sigma 1 D B x₀ ∅ ≤ sigmaHat 1 D B x₀ ∅ := by
  intro G B D x₀
  have hassp : IsAdmissibleDSIS G 1 D B := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j hadj
      fin_cases i <;> fin_cases j <;> simp [G, B] at hadj ⊢
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [B]
    · intro i
      fin_cases i <;> norm_num [D]
    · intro i
      fin_cases i <;> norm_num [D]
    · intro i
      fin_cases i <;> simp [B, Fin.sum_univ_three] <;> norm_num
  have hsymm : B.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [B]
  have hirr : B.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos hassp.B_nonneg]
    intro i j
    fin_cases i <;> fin_cases j
    · refine ⟨2, by omega, ?_⟩
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_three]
    · refine ⟨1, by omega, ?_⟩
      simp [B]
    · refine ⟨2, by omega, ?_⟩
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_three]
    · refine ⟨1, by omega, ?_⟩
      simp [B]
    · refine ⟨2, by omega, ?_⟩
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    · refine ⟨1, by omega, ?_⟩
      simp [B]
    · refine ⟨2, by omega, ?_⟩
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_three]
    · refine ⟨1, by omega, ?_⟩
      simp [B]
    · refine ⟨2, by omega, ?_⟩
      simp [B, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hρ0 : Matrix.perronRoot (deletedTransitionMatrix 1 D B ∅) < 1 := by
    refine Matrix.perronRoot_lt_of_exists_pos_mulVec_lt
      (deletedTransitionMatrix_nonneg hassp ∅) zero_lt_one (w := ![20, 13, 11])
      (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ ?_)
    fin_cases i <;>
      simp [deletedTransitionMatrix_empty, transitionMatrix_apply, D, B, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hx₀_ioo : ∀ i : Fin 3, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> (simp only [Set.mem_Ioo, x₀]; constructor <;> norm_num)
  have hx₀ : ∀ i : Fin 3, x₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Set.Ioo_subset_Icc_self (hx₀_ioo i)
  have hx1_0 : deletedTrajectory 1 D B ∅ x₀ 1 0 = 1803 / 4000 := by
    simp [deletedTrajectory_def, dsisTrajectory_def, dsisStep_apply, deleteEdgesB_empty,
      D, B, Fin.sum_univ_three, x₀]
    norm_num
  have hx1_1 : deletedTrajectory 1 D B ∅ x₀ 1 1 = 8267 / 100000 := by
    simp [deletedTrajectory_def, dsisTrajectory_def, dsisStep_apply, deleteEdgesB_empty,
      D, B, Fin.sum_univ_three, x₀]
    norm_num
  have hx1_2 : deletedTrajectory 1 D B ∅ x₀ 1 2 = 421 / 50000 := by
    simp [deletedTrajectory_def, dsisTrajectory_def, dsisStep_apply, deleteEdgesB_empty,
      D, B, Fin.sum_univ_three, x₀]
    norm_num
  have hx2_2 : (65 / 1000 : ℝ) ≤ deletedTrajectory 1 D B ∅ x₀ 2 2 := by
    have hstep2 : deletedTrajectory 1 D B ∅ x₀ 2 2 =
        dsisStep 1 D B (deletedTrajectory 1 D B ∅ x₀ 1) 2 := by
      simp [deletedTrajectory_succ, deleteEdgesB_empty]
    rw [hstep2, dsisStep_apply, Fin.sum_univ_three, hx1_0, hx1_1, hx1_2]
    norm_num [D, B]
  have hprime1 : sigmaPrime 1 D B x₀ ∅ 1 = 247 / 2000 := by
    rw [sigmaPrime_def, Finset.sum_range_one, l1Norm_def, Fin.sum_univ_three]
    simp only [deletedTrajectory_zero_time, Pi.sub_apply, hx1_0, hx1_1, hx1_2]
    norm_num [x₀]
  have hpeak1 : (8267 / 100000 : ℝ) ≤ peakInfectionVector 1 D B ∅ x₀ 1 := by
    rw [← hx1_1]
    exact deletedTrajectory_le_peakInfectionVector hassp ∅ hx₀ 1 1
  have hpeak2 : (65 / 1000 : ℝ) ≤ peakInfectionVector 1 D B ∅ x₀ 2 :=
    hx2_2.trans (deletedTrajectory_le_peakInfectionVector hassp ∅ hx₀ 2 2)
  have hsigma : (127 / 1000 : ℝ) ≤ sigma 1 D B x₀ ∅ := by
    rw [sigma_eq_sum_sub hassp hx₀ ∅, Fin.sum_univ_three]
    have h0 : 0 ≤ peakInfectionVector 1 D B ∅ x₀ 0 - x₀ 0 :=
      sub_nonneg.mpr (init_le_peakInfectionVector hassp ∅ hx₀ 0).1
    have hx01 : x₀ 1 = 1 / 100 := rfl
    have hx02 : x₀ 2 = 1 / 100 := rfl
    linarith
  exact ⟨hassp, hsymm, hirr, hρ0, hx₀_ioo, by linarith, sigma_le_sigmaHat hassp ∅ hρ0 hx₀⟩

end K2Counterexamples

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness on $K_3$ -/

section K3Witness

/-- Concrete infection rate matrix on the complete 3-node graph $K_3$ (`Fin 3`) with off-diagonal
rate $1/10$ and zero diagonal. -/
noncomputable def k3B : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1 / 10

/-- Definitional expansion of `k3B`. -/
theorem k3B_def : k3B = Matrix.of fun i j ↦ if i = j then 0 else 1 / 10 := by rfl

/-- Concrete healing rate vector $D_i = 1/2$ on $K_3$ (`Fin 3`). -/
noncomputable def k3D : Fin 3 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional expansion of `k3D`. -/
theorem k3D_def : k3D = fun _ ↦ 1 / 2 := by rfl

/-- The $K_3$ parameter instance `(G = ⊤, h = 1, D = 1/2, B = k3B)` satisfies `IsAdmissibleDSIS`
(Assumptions 1 and 2). -/
theorem k3_isAdmissibleDSIS :
    IsAdmissibleDSIS (⊤ : SimpleGraph (Fin 3)) 1 k3D k3B := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hadj
    fin_cases i <;> fin_cases j <;> simp [k3B] at hadj ⊢
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [k3B]
  · intro i
    norm_num [k3D]
  · intro i
    norm_num [k3D]
  · intro i
    fin_cases i <;> simp [k3B, Fin.sum_univ_three] <;> norm_num

/-- The infection matrix `k3B` on $K_3$ is symmetric (`k3B.IsSymm`). -/
theorem k3B_isSymm : k3B.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [k3B]

/-- The infection matrix `k3B` on $K_3$ satisfies Assumption 3 (`k3B.IsIrreducible`). -/
theorem k3B_isIrreducible : k3B.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos k3_isAdmissibleDSIS.B_nonneg]
  intro i j
  fin_cases i <;> fin_cases j
  · refine ⟨2, by omega, ?_⟩; simp [k3B, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨2, by omega, ?_⟩; simp [k3B, sq, Matrix.mul_apply, Fin.sum_univ_three]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨1, by omega, ?_⟩; simp [k3B]
  · refine ⟨2, by omega, ?_⟩; simp [k3B, sq, Matrix.mul_apply, Fin.sum_univ_three]

/-- The transition matrix $\mathbf{M} = \mathbf{I} - \mathbf{D} + \mathbf{B}$ on $K_3$ has exact
Perron root $\rho(\mathbf{M}) = 7/10 < 1$. -/
theorem k3_perronRoot_transitionMatrix :
    Matrix.perronRoot (transitionMatrix 1 k3D k3B) = 7 / 10 ∧
      Matrix.perronRoot (transitionMatrix 1 k3D k3B) < 1 := by
  have hirr := transitionMatrix_isIrreducible k3_isAdmissibleDSIS k3B_isIrreducible
  have heig : transitionMatrix 1 k3D k3B *ᵥ (fun _ : Fin 3 ↦ (1 : ℝ)) =
      (7 / 10 : ℝ) • (fun _ : Fin 3 ↦ (1 : ℝ)) := by
    ext i
    fin_cases i <;>
      simp [transitionMatrix_apply, k3D, k3B, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
      norm_num
  have hρ : Matrix.perronRoot (transitionMatrix 1 k3D k3B) = 7 / 10 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hirr (by norm_num) (fun _ ↦ zero_lt_one) heig
  exact ⟨hρ, by linarith⟩

/-- **Joint intended-domain non-vacuity witness on $K_3$**: on the connected 3-node graph $K_3$
(`Fin 3`) with strictly interior initial state $\mathbf{x}(0) = (1/2, 1/2, 1/2)^T \in (0, 1)^3$,
2-edge candidate set $Q = \{s(0, 1), s(1, 2)\}$, and budget $k = 1 < |Q|$, all hypotheses of
Theorem 1, Theorem 2, Proposition 1, and Algorithm 1 hold simultaneously, $\hat{\sigma}$ exhibits
strict supermodularity ($29/92 < 40/92$), and Algorithm 1 returns a 1-edge subset strictly reducing
$\hat{\sigma}$ from $1$ to $13/23$. -/
theorem exists_intended_domain_dsis_witness :
    let G : SimpleGraph (Fin 3) := ⊤
    let x₀ : Fin 3 → ℝ := fun _ ↦ 1 / 2
    let e₁ : Sym2 (Fin 3) := s(0, 1)
    let e₂ : Sym2 (Fin 3) := s(1, 2)
    let Q : Finset (Sym2 (Fin 3)) := {e₁, e₂}
    IsAdmissibleDSIS G 1 k3D k3B ∧
      k3B.IsIrreducible ∧
      Matrix.perronRoot (transitionMatrix 1 k3D k3B) < 1 ∧
      (∀ i, x₀ i ∈ Set.Ioo (0 : ℝ) 1) ∧
      Tendsto (dsisTrajectory 1 k3D k3B x₀) atTop (𝓝 0) ∧
      sigma 1 k3D k3B x₀ ∅ ≤ sigmaHat 1 k3D k3B x₀ ∅ ∧
      sigmaHat 1 k3D k3B x₀ ∅ = 1 ∧
      sigmaHat 1 k3D k3B x₀ {e₁} = 13 / 23 ∧
      sigmaHat 1 k3D k3B x₀ {e₂} = 13 / 23 ∧
      sigmaHat 1 k3D k3B x₀ Q = 1 / 4 ∧
      sigmaHat 1 k3D k3B x₀ {e₂} - sigmaHat 1 k3D k3B x₀ Q <
        sigmaHat 1 k3D k3B x₀ ∅ - sigmaHat 1 k3D k3B x₀ {e₁} ∧
      greedyEdgeDeletion 1 k3D k3B x₀ Q 1 ⊆ Q ∧
      (greedyEdgeDeletion 1 k3D k3B x₀ Q 1).card = 1 ∧
      sigmaHat 1 k3D k3B x₀ (greedyEdgeDeletion 1 k3D k3B x₀ Q 1) = 13 / 23 := by
  intro G x₀ e₁ e₂ Q
  have hρ := k3_perronRoot_transitionMatrix.2
  have hρP (P : Finset (Sym2 (Fin 3))) :
      Matrix.perronRoot (deletedTransitionMatrix 1 k3D k3B P) < 1 :=
    perronRoot_deletedTransitionMatrix_lt_one k3_isAdmissibleDSIS hρ P
  have hx₀_ioo : ∀ i : Fin 3, x₀ i ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ by
    simp only [Set.mem_Ioo, x₀]; constructor <;> norm_num
  have hx₀ : ∀ i : Fin 3, x₀ i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ Set.Ioo_subset_Icc_self (hx₀_ioo i)
  have hsolve (P : Finset (Sym2 (Fin 3))) (v : Fin 3 → ℝ)
      (hv : (1 - deletedTransitionMatrix 1 k3D k3B P) *ᵥ v = x₀) :
      (1 - deletedTransitionMatrix 1 k3D k3B P)⁻¹ *ᵥ x₀ = v := by
    have hunit := Matrix.isUnit_one_sub_of_perronRoot_lt_one (hρP P)
    rw [← hv, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hhat_empty : sigmaHat 1 k3D k3B x₀ ∅ = 1 := by
    have hv := hsolve ∅ (fun _ ↦ 5 / 3) (by
      ext i; fin_cases i <;>
        simp [deletedTransitionMatrix_empty, transitionMatrix_apply, k3D, k3B, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, x₀] <;> norm_num)
    rw [sigmaHat_eq_sum_mulVec, ← Matrix.mulVec_mulVec, hv]
    simp [deleteEdgesB_empty, k3B, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hhat_e1 : sigmaHat 1 k3D k3B x₀ {e₁} = 13 / 23 := by
    have hv := hsolve {e₁} ![30 / 23, 30 / 23, 35 / 23] (by
      ext i; fin_cases i <;>
        simp [deletedTransitionMatrix_eq_transitionMatrix, transitionMatrix_apply,
          deleteEdgesB_apply, k3D, k3B, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x₀] <;>
        norm_num)
    rw [sigmaHat_eq_sum_mulVec, ← Matrix.mulVec_mulVec, hv]
    simp [deleteEdgesB_apply, k3B, e₁, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hhat_e2 : sigmaHat 1 k3D k3B x₀ {e₂} = 13 / 23 := by
    have hv := hsolve {e₂} ![35 / 23, 30 / 23, 30 / 23] (by
      ext i; fin_cases i <;>
        simp [deletedTransitionMatrix_eq_transitionMatrix, transitionMatrix_apply,
          deleteEdgesB_apply, k3D, k3B, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three, x₀] <;>
        norm_num)
    rw [sigmaHat_eq_sum_mulVec, ← Matrix.mulVec_mulVec, hv]
    simp [deleteEdgesB_apply, k3B, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hhat_Q : sigmaHat 1 k3D k3B x₀ Q = 1 / 4 := by
    have hv := hsolve Q ![5 / 4, 1, 5 / 4] (by
      ext i; fin_cases i <;>
        simp [deletedTransitionMatrix_eq_transitionMatrix, transitionMatrix_apply,
          deleteEdgesB_apply, k3D, k3B, Q, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
          x₀] <;> norm_num)
    rw [sigmaHat_eq_sum_mulVec, ← Matrix.mulVec_mulVec, hv]
    simp [deleteEdgesB_apply, k3B, Q, e₁, e₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hne_e : e₁ ≠ e₂ := by decide
  have hQcard : Q.card = 2 := by
    simp [Q, Finset.card_pair hne_e]
  have hGA_sub : greedyEdgeDeletion 1 k3D k3B x₀ Q 1 ⊆ Q :=
    greedyEdgeDeletion_subset 1 k3D k3B x₀ Q 1
  have hGA_card : (greedyEdgeDeletion 1 k3D k3B x₀ Q 1).card = 1 :=
    card_greedyEdgeDeletion_of_le 1 k3D k3B x₀ Q (k := 1) (by omega)
  have hGA_hat : sigmaHat 1 k3D k3B x₀ (greedyEdgeDeletion 1 k3D k3B x₀ Q 1) = 13 / 23 := by
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hGA_card
    have he_mem : e ∈ Q := hGA_sub (by rw [he_eq]; exact Finset.mem_singleton_self e)
    rw [he_eq]
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at he_mem
    rcases he_mem with rfl | rfl
    · exact hhat_e1
    · exact hhat_e2
  exact ⟨k3_isAdmissibleDSIS, k3B_isIrreducible, hρ, hx₀_ioo,
    (dsisTrajectory_tendsto_zero k3_isAdmissibleDSIS hρ hx₀).2,
    sigma_le_sigmaHat k3_isAdmissibleDSIS ∅ (hρP ∅) hx₀,
    hhat_empty, hhat_e1, hhat_e2, hhat_Q, by linarith, hGA_sub, hGA_card, hGA_hat⟩

end K3Witness

end Papers.arxiv_2606_30142
