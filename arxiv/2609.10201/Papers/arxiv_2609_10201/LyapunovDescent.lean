module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diana Vieira Fernandes and Carlos Santos Silva, "Distributed Vector Assembly via Selector-Anchored
Diffusion with Local Innovation", arXiv:2609.10201 (v2), https://arxiv.org/abs/2609.10201v2.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Optimization.NonlinearProgramming.MeritFunction
public import Papers.arxiv_2609_10201.OuterLoopSmallGain

/-!
# Lyapunov Functional, Perturbed One-Step Descent, and Estimator Absorption

Formalizes the symmetric spectral estimator-increment bound (`eq:eT_deltas_bound`, Appendix C.1),
the extended-real and feasible-restricted composite Lyapunov potential $\Psi$ (`eq:Psi_conf`),
the perturbed one-step descent theorem (`thm:suffdec_conf`, Appendix C.2) together with its exact
local block substitution variant (`rem:exact_local_substitution`, Appendix H.3), pointwise
sufficient decrease (`cor:pointwise_descent`, `eq:pointwise_absorb`), the coupled trajectory
estimator $\ell_2$-gain bound (`lem:l2_gain`, Appendix D), and the finite-horizon summed-absorption
corollary (`cor:absorption`, `eq:absorb_cond`, `eq:T_min_abs`, Appendix E) from
`arXiv:2609.10201v2` under standard Lean axioms.

## Main declarations

- **Estimator-increment spectral bound and tracking residual (`eq:eT_deltas_bound`)**:
  - `Papers.arxiv_2609_10201.norm_pow_stackedSystemMat_mulVec_le_sub_id`,
    `Papers.arxiv_2609_10201.norm_terminal_error_le_ratio_mul_sub`,
    `Papers.arxiv_2609_10201.norm_terminal_error_block_le_ratio_mul_sub`,
    `Papers.arxiv_2609_10201.next_tracking_residual_eq`.
- **Composite Lyapunov functional (`eq:Psi_conf`)**:
  - `Papers.arxiv_2609_10201.lyapunovPsi`, `Papers.arxiv_2609_10201.lyapunovPsi_def`,
    `Papers.arxiv_2609_10201.lyapunovPsiReal`, `Papers.arxiv_2609_10201.lyapunovPsiReal_def`,
    `Papers.arxiv_2609_10201.lyapunovPsi_of_mem`,
    `Papers.arxiv_2609_10201.lyapunovPsi_of_notMem`,
    `Papers.arxiv_2609_10201.lyapunovPsi_ne_bot`.
- **Perturbed one-step descent (`thm:suffdec_conf`, `rem:exact_local_substitution`)**:
  - `Papers.arxiv_2609_10201.perturbed_one_step_descent`,
    `Papers.arxiv_2609_10201.exactLocalOuterStep`,
    `Papers.arxiv_2609_10201.exactLocalOuterStep_def`,
    `Papers.arxiv_2609_10201.perturbed_one_step_descent_exactLocalSub`.
- **Pointwise sufficient decrease (`cor:pointwise_descent`, `eq:pointwise_absorb`)**:
  - `Papers.arxiv_2609_10201.pointwise_one_step_descent`,
    `Papers.arxiv_2609_10201.pointwise_one_step_descent_exactLocalSub`,
    `Papers.arxiv_2609_10201.exists_pointwise_sufficient_decrease_traj`.
- **Estimator $\ell_2$-gain and summed absorption (`lem:l2_gain`, `cor:absorption`)**:
  - `Papers.arxiv_2609_10201.estimator_l2_gain_bound`,
    `Papers.arxiv_2609_10201.summed_absorption_bound`,
    `Papers.arxiv_2609_10201.summed_absorption_of_ge_minAbsorptionRounds`,
    `Papers.arxiv_2609_10201.exactLocalCoupledIterate`,
    `Papers.arxiv_2609_10201.exactLocalCoupledIterate_mem_jointFeasibleSet`,
    `Papers.arxiv_2609_10201.small_gain_2ts_exactLocalSub`,
    `Papers.arxiv_2609_10201.summed_absorption_bound_exactLocalSub`.

## Source correspondence

- `arXiv_version_1.tex` (`arXiv:2609.10201v2`):
  - Section V (`eq:eT_deltas_bound`, `eq:Psi_conf`, `thm:suffdec_conf`, `cor:pointwise_descent`,
    `eq:pointwise_absorb`) and Appendix C.1–C.3:
    `norm_pow_stackedSystemMat_mulVec_le_sub_id`, `norm_terminal_error_le_ratio_mul_sub`,
    `norm_terminal_error_block_le_ratio_mul_sub`, `next_tracking_residual_eq`, `lyapunovPsi`,
    `lyapunovPsiReal`, `lyapunovPsi_of_mem`, `perturbed_one_step_descent`,
    `pointwise_one_step_descent`, `exists_pointwise_sufficient_decrease_traj`.
  - Appendix D (`lem:l2_gain`), Appendix E (`cor:absorption`, `eq:absorb_cond`, `eq:T_min_abs`),
    and Appendix H.3 (`rem:exact_local_substitution`):
    `estimator_l2_gain_bound`, `summed_absorption_bound`,
    `summed_absorption_of_ge_minAbsorptionRounds`, `exactLocalOuterStep`,
    `exactLocalCoupledIterate`, `small_gain_2ts_exactLocalSub`,
    `perturbed_one_step_descent_exactLocalSub`, `pointwise_one_step_descent_exactLocalSub`,
    `summed_absorption_bound_exactLocalSub`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix InnerProductSpace Topology Gradient

namespace Papers.arxiv_2609_10201

/-! ### Spectral estimator-increment bound (`eq:eT_deltas_bound`, Appendix C.1) -/

private lemma stackedSystemMat_pow_isHermitian {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) (T : ℕ) :
    (stackedSystemMat G P α ^ T).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_pow]
  exact congrArg (· ^ T) (stackedSystemMat_isSymm G P α)

private lemma norm_toEucl_pow_stackedSystemMat_mulVec_le {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) (T : ℕ) (e : Fin N × Fin d → ℝ) :
    ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e)‖ ≤
      dliContractionFactor G P α ^ T * ‖toEucl e‖ := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc
      ‖toEucl (stackedSystemMat G P α *ᵥ ((stackedSystemMat G P α ^ T) *ᵥ e))‖ ≤
          dliContractionFactor G P α * ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e)‖ :=
        norm_toEucl_stackedSystemMat_mulVec_le G P α _
      _ ≤ dliContractionFactor G P α * (dliContractionFactor G P α ^ T * ‖toEucl e‖) :=
        mul_le_mul_of_nonneg_left ih (dliContractionFactor_nonneg G P α)
      _ = dliContractionFactor G P α ^ (T + 1) * ‖toEucl e‖ := by ring

private lemma abs_eigenvalues_pow_stackedSystemMat_le {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) (T : ℕ)
    (k : Fin N × Fin d) :
    |(stackedSystemMat_pow_isHermitian G P α T).eigenvalues k| ≤
      dliContractionFactor G P α ^ T := by
  let hB := stackedSystemMat_pow_isHermitian G P α T
  let v : EuclideanSpace ℝ (Fin N × Fin d) := hB.eigenvectorBasis k
  have hv_norm : ‖v‖ = 1 := hB.eigenvectorBasis.orthonormal.1 k
  have hBv : toEucl ((stackedSystemMat G P α ^ T) *ᵥ v.ofLp) = hB.eigenvalues k • v := by
    apply PiLp.ext fun p ↦ ?_
    have hmul := congrFun (hB.mulVec_eigenvectorBasis k) p
    simpa [toEucl_apply, v] using hmul
  calc
    |hB.eigenvalues k| = |hB.eigenvalues k| * ‖v‖ := by rw [hv_norm, mul_one]
    _ = ‖hB.eigenvalues k • v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ v.ofLp)‖ := by rw [hBv]
    _ ≤ dliContractionFactor G P α ^ T * ‖toEucl v.ofLp‖ :=
      norm_toEucl_pow_stackedSystemMat_mulVec_le G P α T v.ofLp
    _ = dliContractionFactor G P α ^ T := by
      have hv_eq : toEucl v.ofLp = v := rfl
      rw [hv_eq, hv_norm, mul_one]

private lemma eigenbasis_pow_stackedSystemMat_sq {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ) (T : ℕ) (e₀ : Fin N × Fin d → ℝ) :
    let hB := stackedSystemMat_pow_isHermitian G P α T
    let c : Fin N × Fin d → ℝ := fun k ↦ hB.eigenvectorBasis.repr (toEucl e₀) k
    ‖toEucl e₀‖ ^ 2 = ∑ k, (c k) ^ 2 ∧
      ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e₀)‖ ^ 2 =
        ∑ k, (hB.eigenvalues k) ^ 2 * (c k) ^ 2 ∧
      ‖toEucl (((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀)‖ ^ 2 =
        ∑ k, (hB.eigenvalues k - 1) ^ 2 * (c k) ^ 2 := by
  intro hB c
  let B := stackedSystemMat G P α ^ T
  let z : EuclideanSpace ℝ (Fin N × Fin d) := toEucl e₀
  have hz_expand : z = ∑ k, c k • hB.eigenvectorBasis k :=
    (hB.eigenvectorBasis.sum_repr z).symm
  have hBk : ∀ k : Fin N × Fin d,
      Matrix.toEuclideanCLM (𝕜 := ℝ) B (hB.eigenvectorBasis k) =
        hB.eigenvalues k • hB.eigenvectorBasis k := by
    intro k
    apply PiLp.ext fun p ↦ ?_
    have hmul := congrFun (hB.mulVec_eigenvectorBasis k) p
    simpa [Matrix.toLpLin_apply] using hmul
  have hBz : toEucl (B *ᵥ e₀) =
      ∑ k, (hB.eigenvalues k * c k) • hB.eigenvectorBasis k := by
    have hact : toEucl (B *ᵥ e₀) = Matrix.toEuclideanCLM (𝕜 := ℝ) B z := rfl
    rw [hact]
    conv_lhs => rw [hz_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hBk k, smul_smul, mul_comm (c k)]
  have hB1z : toEucl ((B - 1) *ᵥ e₀) =
      ∑ k, ((hB.eigenvalues k - 1) * c k) • hB.eigenvectorBasis k := by
    have hsub_eq : toEucl ((B - 1) *ᵥ e₀) = toEucl (B *ᵥ e₀) - z := by
      ext p; simp [Matrix.sub_mulVec, z]
    rw [hsub_eq, hBz]
    conv_lhs => rhs; rw [hz_expand]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_smul]
    ring_nf
  have hnorm0 : ‖toEucl e₀‖ ^ 2 = ∑ k, (c k) ^ 2 := by
    change ‖z‖ ^ 2 = ∑ k, (c k) ^ 2
    conv_lhs => rw [hz_expand]
    rw [← real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hnormB : ‖toEucl (B *ᵥ e₀)‖ ^ 2 = ∑ k, (hB.eigenvalues k) ^ 2 * (c k) ^ 2 := by
    rw [hBz, ← real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  have hnormB1 : ‖toEucl ((B - 1) *ᵥ e₀)‖ ^ 2 = ∑ k, (hB.eigenvalues k - 1) ^ 2 * (c k) ^ 2 := by
    rw [hB1z, ← real_inner_self_eq_norm_sq, hB.eigenvectorBasis.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [starRingEnd_apply, star_trivial]
    ring
  exact ⟨hnorm0, hnormB, hnormB1⟩

/-- **Spectral estimator-increment inequality (Appendix C.1)**: Because
$\mathbf A_{\mathrm{sys}}^T$ is symmetric with eigenvalues in $[-\sigma^T, \sigma^T]$,
$(1 - \sigma^T) \|\mathbf A_{\mathrm{sys}}^T \mathbf e_0\|_2 \le
\sigma^T \|(\mathbf A_{\mathrm{sys}}^T - I) \mathbf e_0\|_2$ whenever $\sigma \le 1$. -/
theorem norm_pow_stackedSystemMat_mulVec_le_sub_id {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) (α : ℝ)
    (hσ : dliContractionFactor G P α ≤ 1) (T : ℕ) (e₀ : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    (1 - σ ^ T) * ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e₀)‖ ≤
      σ ^ T * ‖toEucl (((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀)‖ := by
  intro σ
  have hσ₀ : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have ha₀ : 0 ≤ σ ^ T := pow_nonneg hσ₀ T
  have ha₁ : σ ^ T ≤ 1 := pow_le_one₀ hσ₀ hσ
  obtain ⟨_, hnormB, hnormB1⟩ := eigenbasis_pow_stackedSystemMat_sq G P α T e₀
  have hsq :
      ((1 - σ ^ T) * ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e₀)‖) ^ 2 ≤
        (σ ^ T * ‖toEucl (((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀)‖) ^ 2 := by
    rw [mul_pow, mul_pow, hnormB, hnormB1, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    set μ := (stackedSystemMat_pow_isHermitian G P α T).eigenvalues k
    set ck := (stackedSystemMat_pow_isHermitian G P α T).eigenvectorBasis.repr (toEucl e₀) k
    have hμ_abs : |μ| ≤ σ ^ T := abs_eigenvalues_pow_stackedSystemMat_le G P α T k
    obtain ⟨hμ_lo, hμ_hi⟩ := abs_le.mp hμ_abs
    have h1 : 0 ≤ (1 - σ ^ T) * |μ| := mul_nonneg (by linarith) (abs_nonneg μ)
    have h2 : (1 - σ ^ T) * |μ| ≤ σ ^ T * (1 - μ) := by
      have hsub : σ ^ T * (1 - μ) - (1 - σ ^ T) * |μ| = σ ^ T - |μ| + σ ^ T * (|μ| - μ) := by
        ring
      have hμ_le_abs : μ ≤ |μ| := le_abs_self μ
      have hprod : 0 ≤ σ ^ T * (|μ| - μ) := mul_nonneg ha₀ (by linarith)
      linarith
    have hpow2 : ((1 - σ ^ T) * |μ|) ^ 2 ≤ (σ ^ T * (1 - μ)) ^ 2 :=
      pow_le_pow_left₀ h1 h2 2
    calc
      (1 - σ ^ T) ^ 2 * (μ ^ 2 * ck ^ 2) = ((1 - σ ^ T) * |μ|) ^ 2 * ck ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      _ ≤ (σ ^ T * (1 - μ)) ^ 2 * ck ^ 2 :=
        mul_le_mul_of_nonneg_right hpow2 (sq_nonneg _)
      _ = (σ ^ T) ^ 2 * ((μ - 1) ^ 2 * ck ^ 2) := by ring
  have hlhs : 0 ≤ (1 - σ ^ T) * ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e₀)‖ :=
    mul_nonneg (by linarith) (norm_nonneg _)
  have hrhs : 0 ≤ σ ^ T * ‖toEucl (((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀)‖ :=
    mul_nonneg ha₀ (norm_nonneg _)
  nlinarith

/-- **Estimator-increment bound (`eq:eT_deltas_bound`, block-decision form)**:
$\|\mathbf e^{k,T}\|_2 \le \frac{\sigma^T}{1 - \sigma^T} \|\mathbf s^{k,T} - \mathbf s^{k,0}\|_2$
when $\sigma < 1$ and $T \ge 1$. -/
theorem norm_terminal_error_block_le_ratio_mul_sub {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1) {T : ℕ} (hT : 1 ≤ T)
    (u_curr : ∀ i : Fin N, Fin (P.blockDim i) → ℝ) (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let s_next := dliInnerRun G P α T u_curr s_curr
    let e_T := s_next - consensusStack N (assembleVec P u_curr)
    ‖toEucl e_T‖ ≤ (σ ^ T / (1 - σ ^ T)) * ‖toEucl (s_next - s_curr)‖ := by
  intro σ s_next e_T
  let e₀ := s_curr - consensusStack N (assembleVec P u_curr)
  have heT_eq : e_T = (stackedSystemMat G P α ^ T) *ᵥ e₀ :=
    dliInnerRun_sub_consensusStack G P α T u_curr s_curr
  have hds_eq : s_next - s_curr = ((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← heT_eq]
    ext p; simp [e_T, e₀]
  have hσ₀ : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hT0 : T ≠ 0 := by omega
  have hden : 0 < 1 - σ ^ T := sub_pos.mpr (pow_lt_one₀ hσ₀ hσ hT0)
  have hmul := norm_pow_stackedSystemMat_mulVec_le_sub_id G P α hσ.le T e₀
  rw [← heT_eq, ← hds_eq] at hmul
  rw [div_mul_eq_mul_div, le_div_iff₀ hden, mul_comm]
  exact hmul

/-- **Estimator-increment bound (`eq:eT_deltas_bound`, global Euclidean vector form)**:
$\|\mathbf e^{k,T}\|_2 \le \frac{\sigma^T}{1 - \sigma^T} \|\mathbf s^{k,T} - \mathbf s^{k,0}\|_2$
when $\sigma < 1$ and $T \ge 1$. -/
theorem norm_terminal_error_le_ratio_mul_sub {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1) {T : ℕ} (hT : 1 ≤ T)
    (u_curr : EuclideanSpace ℝ (Fin d)) (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    let e_T := s_next - consensusStack N u_curr.ofLp
    ‖toEucl e_T‖ ≤ (σ ^ T / (1 - σ ^ T)) * ‖toEucl (s_next - s_curr)‖ := by
  have hasm : assembleVec P (fun i ↦ (toBlockEucl P i u_curr).ofLp) = u_curr.ofLp :=
    congrArg ofEucl (assembleEucl_toBlockEucl P u_curr)
  simpa only [hasm] using
    norm_terminal_error_block_le_ratio_mul_sub G P hσ hT
      (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr

/-- **Next-step tracking residual identity (`eq:eT_deltas_bound`, line 481)**:
$r^{k+1} = \mathbf s^{k+1,0} - \mathbf H u^{k+1} = \mathbf e^{k,T} - \mathbf H(u^{k+1} - u^k)$. -/
theorem next_tracking_residual_eq (N : ℕ) {d : ℕ} (s_next : Fin N × Fin d → ℝ)
    (u_curr u_next : Fin d → ℝ) :
    let e_T := s_next - consensusStack N u_curr
    s_next - consensusStack N u_next = e_T - consensusStack N (u_next - u_curr) :=
  outer_error_warmstart N s_next u_curr u_next

private lemma quadratic_form_sub_pow_stackedSystemMat {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1) (T : ℕ) (e₀ : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    ((1 - σ ^ T) / (1 + σ ^ T)) * ‖toEucl (((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀)‖ ^ 2 ≤
      ‖toEucl e₀‖ ^ 2 - ‖toEucl ((stackedSystemMat G P α ^ T) *ᵥ e₀)‖ ^ 2 := by
  intro σ
  have hσ₀ : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have ha₀ : 0 ≤ σ ^ T := pow_nonneg hσ₀ T
  have ha₁ : σ ^ T ≤ 1 := pow_le_one₀ hσ₀ hσ.le
  have hden : 0 < 1 + σ ^ T := by linarith
  obtain ⟨hnorm0, hnormB, hnormB1⟩ := eigenbasis_pow_stackedSystemMat_sq G P α T e₀
  rw [hnorm0, hnormB, hnormB1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set μ := (stackedSystemMat_pow_isHermitian G P α T).eigenvalues k
  set ck := (stackedSystemMat_pow_isHermitian G P α T).eigenvectorBasis.repr (toEucl e₀) k
  have hμ_abs : |μ| ≤ σ ^ T := abs_eigenvalues_pow_stackedSystemMat_le G P α T k
  obtain ⟨hμ_lo, hμ_hi⟩ := abs_le.mp hμ_abs
  have heig_ineq : ((1 - σ ^ T) / (1 + σ ^ T)) * (μ - 1) ^ 2 ≤ 1 - μ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hden]
    have hdiff : (1 - μ ^ 2) * (1 + σ ^ T) - (1 - σ ^ T) * (μ - 1) ^ 2 =
        2 * (1 - μ) * (σ ^ T + μ) := by ring
    have h1μ : 0 ≤ 1 - μ := by linarith
    have haμ : 0 ≤ σ ^ T + μ := by linarith
    have hprod : 0 ≤ 2 * (1 - μ) * (σ ^ T + μ) := by positivity
    linarith
  calc
    ((1 - σ ^ T) / (1 + σ ^ T)) * ((μ - 1) ^ 2 * ck ^ 2) =
        (((1 - σ ^ T) / (1 + σ ^ T)) * (μ - 1) ^ 2) * ck ^ 2 := by ring
    _ ≤ (1 - μ ^ 2) * ck ^ 2 := mul_le_mul_of_nonneg_right heig_ineq (sq_nonneg _)
    _ = ck ^ 2 - μ ^ 2 * ck ^ 2 := by ring

/-! ### Composite Lyapunov functional (`eq:Psi_conf`) -/

/-- Extended-real composite Lyapunov potential (`eq:Psi_conf`):
$\Psi(u, \mathbf s) := F(u) + \frac{\kappa_s}{2}\|\mathbf s - \mathbf 1_N \otimes u\|_2^2 +
\iota_{\mathcal U}(u)$. -/
noncomputable def lyapunovPsi {N d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) : EReal :=
  (F ξ.1 : EReal) +
    (((κ_s / 2) * ‖ξ.2 - toEucl (consensusStack N ξ.1.ofLp)‖ ^ 2 : ℝ) : EReal) +
    Optimization.erealIndicator U ξ.1

/-- Defining equation for `lyapunovPsi`. -/
theorem lyapunovPsi_def {N d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovPsi U F κ_s ξ =
      (F ξ.1 : EReal) +
        (((κ_s / 2) * ‖ξ.2 - toEucl (consensusStack N ξ.1.ofLp)‖ ^ 2 : ℝ) : EReal) +
        Optimization.erealIndicator U ξ.1 := rfl

/-- Real-valued restriction of the Lyapunov potential on $\mathcal U$:
$\Psi_{\mathbb R}(u, \mathbf s) =
F(u) + \frac{\kappa_s}{2}\|\mathbf s - \mathbf 1_N \otimes u\|_2^2$. -/
noncomputable def lyapunovPsiReal {N d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin N × Fin d)) : ℝ :=
  F u + (κ_s / 2) * ‖s - toEucl (consensusStack N u.ofLp)‖ ^ 2

/-- Defining equation for `lyapunovPsiReal`. -/
theorem lyapunovPsiReal_def {N d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovPsiReal F κ_s u s =
      F u + (κ_s / 2) * ‖s - toEucl (consensusStack N u.ofLp)‖ ^ 2 := rfl

/-- On $u \in \mathcal U$, `lyapunovPsi U F κ_s (u, s)` coincides with the coercion of
`lyapunovPsiReal F κ_s u s` into `EReal`. -/
theorem lyapunovPsi_of_mem {N d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U)
    (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovPsi U F κ_s (u, s) = (lyapunovPsiReal F κ_s u s : EReal) := by
  rw [lyapunovPsi_def, lyapunovPsiReal_def, Optimization.erealIndicator_of_mem hu,
    add_zero, EReal.coe_add]

/-- Outside $\mathcal U$ ($u \notin \mathcal U$), `lyapunovPsi U F κ_s (u, s)` equals `⊤`. -/
theorem lyapunovPsi_of_notMem {N d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∉ U)
    (s : EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovPsi U F κ_s (u, s) = ⊤ := by
  rw [lyapunovPsi_def, Optimization.erealIndicator_of_notMem hu]
  exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)

/-- `lyapunovPsi` never takes the value `⊥`. -/
theorem lyapunovPsi_ne_bot {N d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → ℝ) (κ_s : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d)) :
    lyapunovPsi U F κ_s ξ ≠ ⊥ := by
  by_cases hu : ξ.1 ∈ U
  · rw [lyapunovPsi_of_mem F κ_s hu]
    exact EReal.coe_ne_bot _
  · rw [lyapunovPsi_of_notMem F κ_s hu]
    simp

/-! ### Perturbed one-step descent (`thm:suffdec_conf`, Appendix C.2 & Remark 5) -/

private lemma perturbed_descent_of_grad_mismatch {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    (T : ℕ) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_curr : Fin N × Fin d → ℝ) (g_hat : EuclideanSpace ℝ (Fin d))
    (hmismatch : ‖g_hat - globalCoordMap P g_block u_curr‖ ≤
      maxBlockLip L_block *
        ‖toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr -
          consensusStack N u_curr.ofLp)‖) :
    lyapunovPsiReal F κ_s
        (Optimization.metricProj (jointFeasibleSet P U_block) (u_curr - η • g_hat))
        (toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr)) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s *
          ‖Optimization.metricProj (jointFeasibleSet P U_block) (u_curr - η • g_hat) - u_curr‖ ^ 2 -
        descentCs T (dliContractionFactor G P α) κ_s *
          ‖toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr) -
            toEucl s_curr‖ ^ 2 +
        descentTildeCe ε (maxBlockLip L_block) τ κ_s *
          ‖toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr -
            consensusStack N u_curr.ofLp)‖ ^ 2 := by
  set U := jointFeasibleSet P U_block
  set σ := dliContractionFactor G P α
  set L_blk := maxBlockLip L_block
  set s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
  set u_next := Optimization.metricProj U (u_curr - η • g_hat)
  set e_T := s_next - consensusStack N u_curr.ofLp
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hU_ne : U.Nonempty := jointFeasibleSet_nonempty P hne
  have hU_cl : IsClosed U := jointFeasibleSet_isClosed P hcl
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  have hu_next_mem : u_next ∈ U := Optimization.metricProj_mem hU_ne hU_cl hU_conv _
  set du := u_next - u_curr
  set δ := g_hat - globalCoordMap P g_block u_curr
  have hproj_inner : ⟪g_hat, du⟫_ℝ ≤ -η⁻¹ * ‖du‖ ^ 2 := by
    have hopt :=
      Optimization.inner_sub_metricProj_le_zero hU_ne hU_cl hU_conv (u_curr - η • g_hat) hu
    change ⟪(u_curr - η • g_hat) - u_next, u_curr - u_next⟫_ℝ ≤ 0 at hopt
    have h1 : (u_curr - η • g_hat) - u_next = -du - η • g_hat := by dsimp [du]; abel
    have h2 : u_curr - u_next = -du := by dsimp [du]; abel
    rw [h1, h2] at hopt
    simp only [inner_sub_left, inner_neg_left, inner_neg_right, inner_smul_left,
      real_inner_self_eq_norm_sq, RCLike.conj_to_real] at hopt
    have hmul : η * ⟪g_hat, du⟫_ℝ ≤ -‖du‖ ^ 2 := by linarith
    have hinv_pos : 0 < η⁻¹ := inv_pos.mpr hη
    calc
      ⟪g_hat, du⟫_ℝ = η⁻¹ * (η * ⟪g_hat, du⟫_ℝ) := by
        rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
      _ ≤ η⁻¹ * (-‖du‖ ^ 2) := mul_le_mul_of_nonneg_left hmul hinv_pos.le
      _ = -η⁻¹ * ‖du‖ ^ 2 := by ring
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, u_curr + t • du ∈ U := by
    intro t ht
    have hcomb : (1 - t) • u_curr + t • u_next ∈ U :=
      hU_conv hu hu_next_mem (by linarith [ht.1, ht.2]) ht.1 (sub_add_cancel 1 t)
    have heq : (1 - t) • u_curr + t • u_next = u_curr + t • du := by
      dsimp [du]; rw [smul_sub, sub_smul, one_smul]; abel
    rwa [heq] at hcomb
  have hF_desc :
      F u_next - F u_curr ≤
        -(η⁻¹ - L_g / 2 - descentCu ε) * ‖du‖ ^ 2 + descentCe ε L_blk * ‖toEucl e_T‖ ^ 2 := by
    have hlem := Optimization.descent_lemma_of_gradient_lipschitzOn_segment
      zero_le_one hseg hF_diff hF_lip
    have hu_eq : u_curr + (1 : ℝ) • du = u_next := by dsimp [du]; simp
    rw [hu_eq, one_mul, one_pow, mul_one, hF_grad u_curr hu] at hlem
    have hg_eq : globalCoordMap P g_block u_curr = g_hat - δ := by dsimp [δ]; abel
    rw [hg_eq, inner_sub_left] at hlem
    have hcs : -⟪δ, du⟫_ℝ ≤ ‖δ‖ * ‖du‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm δ du)
    have hyoung : ‖δ‖ * ‖du‖ ≤ descentCu ε * ‖du‖ ^ 2 + descentCe ε L_blk * ‖toEucl e_T‖ ^ 2 := by
      have hsq : 0 ≤ (‖du‖ - ε * ‖δ‖) ^ 2 := sq_nonneg _
      have hy1 : ‖δ‖ * ‖du‖ ≤ (1 / (2 * ε)) * ‖du‖ ^ 2 + (ε / 2) * ‖δ‖ ^ 2 := by
        have h2ε : 0 < 2 * ε := by positivity
        rw [← mul_le_mul_iff_of_pos_left h2ε]
        have hlin :
            (2 * ε) * ((1 / (2 * ε)) * ‖du‖ ^ 2 + (ε / 2) * ‖δ‖ ^ 2) =
              ‖du‖ ^ 2 + ε ^ 2 * ‖δ‖ ^ 2 := by
          field_simp
        linarith
      have hδ_sq : ‖δ‖ ^ 2 ≤ (L_blk * ‖toEucl e_T‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hmismatch 2
      have hce : (ε / 2) * ‖δ‖ ^ 2 ≤ descentCe ε L_blk * ‖toEucl e_T‖ ^ 2 := by
        rw [descentCe_def]
        calc
          (ε / 2) * ‖δ‖ ^ 2 ≤ (ε / 2) * (L_blk * ‖toEucl e_T‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hδ_sq (by positivity)
          _ = (ε / 2) * L_blk ^ 2 * ‖toEucl e_T‖ ^ 2 := by ring
      rw [descentCu_def]
      linarith
    linarith
  let e₀ := s_curr - consensusStack N u_curr.ofLp
  have heT_pow : e_T = (stackedSystemMat G P α ^ T) *ᵥ e₀ := by
    have hasm : assembleVec P (fun i ↦ (toBlockEucl P i u_curr).ofLp) = u_curr.ofLp :=
      congrArg ofEucl (assembleEucl_toBlockEucl P u_curr)
    have h := dliInnerRun_sub_consensusStack G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    simpa only [hasm] using h
  have hds_pow : s_next - s_curr = ((stackedSystemMat G P α ^ T) - 1) *ᵥ e₀ := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← heT_pow]
    ext p; simp [e_T, e₀]
  have hr_next_eq :
      toEucl s_next - toEucl (consensusStack N u_next.ofLp) =
        toEucl e_T - toEucl (consensusStack N du.ofLp) := by
    rw [← toEucl_sub, ← toEucl_sub, outer_error_warmstart N s_next u_curr.ofLp u_next.ofLp]
    rfl
  have htrack_diff :
      ‖toEucl s_next - toEucl (consensusStack N u_next.ofLp)‖ ^ 2 -
        ‖toEucl s_curr - toEucl (consensusStack N u_curr.ofLp)‖ ^ 2 ≤
        -((1 - σ ^ T) / (1 + σ ^ T)) * ‖toEucl s_next - toEucl s_curr‖ ^ 2 +
          τ * ‖toEucl e_T‖ ^ 2 + (1 + τ⁻¹) * (N : ℝ) * ‖du‖ ^ 2 := by
    have hcons_norm : ‖toEucl (consensusStack N du.ofLp)‖ ^ 2 = (N : ℝ) * ‖du‖ ^ 2 := by
      rw [norm_toEucl_consensusStack, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      rfl
    have hcross :
        -2 * ⟪toEucl e_T, toEucl (consensusStack N du.ofLp)⟫_ℝ ≤
          τ * ‖toEucl e_T‖ ^ 2 + τ⁻¹ * (N : ℝ) * ‖du‖ ^ 2 := by
      have hcs := (neg_le_abs _).trans
        (abs_real_inner_le_norm (toEucl e_T) (toEucl (consensusStack N du.ofLp)))
      have hsq : 0 ≤ (τ * ‖toEucl e_T‖ - ‖toEucl (consensusStack N du.ofLp)‖) ^ 2 := sq_nonneg _
      have hy : 2 * (‖toEucl e_T‖ * ‖toEucl (consensusStack N du.ofLp)‖) ≤
          τ * ‖toEucl e_T‖ ^ 2 + τ⁻¹ * ‖toEucl (consensusStack N du.ofLp)‖ ^ 2 := by
        have hτ0 : τ ≠ 0 := hτ.ne'
        have hdiff : τ * (τ * ‖toEucl e_T‖ ^ 2 + τ⁻¹ * ‖toEucl (consensusStack N du.ofLp)‖ ^ 2 -
            2 * (‖toEucl e_T‖ * ‖toEucl (consensusStack N du.ofLp)‖)) =
            (τ * ‖toEucl e_T‖ - ‖toEucl (consensusStack N du.ofLp)‖) ^ 2 := by
          field_simp; ring
        nlinarith
      rw [hcons_norm] at hy
      linarith
    have hspec := quadratic_form_sub_pow_stackedSystemMat G P hσ T e₀
    rw [← heT_pow, ← hds_pow, toEucl_sub] at hspec
    have hr_curr_eq : toEucl s_curr - toEucl (consensusStack N u_curr.ofLp) = toEucl e₀ := rfl
    rw [hr_next_eq, norm_sub_sq_real, hr_curr_eq, hcons_norm]
    linarith
  rw [lyapunovPsiReal_def, lyapunovPsiReal_def, descentTildeCu_def, descentCs_def,
    descentTildeCe_def]
  have hκ_half : 0 ≤ κ_s / 2 := by positivity
  have htrack_scaled := mul_le_mul_of_nonneg_left htrack_diff hκ_half
  linarith

/-- **Theorem 3 (`thm:suffdec_conf`, Perturbed one-step descent)**: Under Lemma 1
($\sigma = \|\mathbf A_{\mathrm{sys}}\|_2 < 1$), Assumption 2 (`ass:smooth_c`), and Assumption 3
(`ass:kl`) on $\mathcal U$, for $T \ge 1$ and positive parameters $\eta, \varepsilon, \tau,
\kappa_s$ satisfying $\tilde c_u > 0$, one outer iteration yields
$\Psi(u^{k+1}, \mathbf s^{k+1,0}) \le \Psi(u^k, \mathbf s^{k,0}) - \tilde c_u \|\Delta u^k\|_2^2
- c_s \|\Delta \mathbf s^k\|_2^2 + \tilde C_e \|\mathbf e^{k,T}\|_2^2$. -/
theorem perturbed_one_step_descent {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (_hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (_hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    let u_next := decentralizedOuterStep P U_block g_block η u_curr s_next
    let e_T := s_next - consensusStack N u_curr.ofLp
    lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
        descentCs T σ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 +
        descentTildeCe ε L_blk τ κ_s * ‖toEucl e_T‖ ^ 2 := by
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
  let g_hat := assembleEucl P fun i ↦
    g_block i
      (Optimization.metricProj (jointFeasibleSet P U_block) (toEucl fun l ↦ s_next (i, l)))
  have hmismatch := norm_estimatedGrad_sub_globalCoordMap_le P
    (jointFeasibleSet_isClosed P hcl) (jointFeasibleSet_convex P hconv)
    g_block L_block hL_nonneg hLip hu s_next
  exact perturbed_descent_of_grad_mismatch P hσ hne hcomp hconv g_block L_block
    hF_diff hF_grad hF_lip T hη hε hτ hκ hu s_curr g_hat hmismatch

/-- Assembled global outer projected update using exact local block substitution
$\check s_i^{k,T}$ (`eq:exact_local_substitution`, `rem:exact_local_substitution`). -/
noncomputable def exactLocalOuterStep {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : EuclideanSpace ℝ (Fin d))
    (s_T : Fin N × Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  let U := jointFeasibleSet P U_block
  let g_hat := assembleEucl P fun i ↦
    g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
      (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l))))
  Optimization.metricProj U (u_curr - η • g_hat)

/-- Defining equation for `exactLocalOuterStep`. -/
theorem exactLocalOuterStep_def {N d : ℕ} (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (η : ℝ) (u_curr : EuclideanSpace ℝ (Fin d))
    (s_T : Fin N × Fin d → ℝ) :
    exactLocalOuterStep P U_block g_block η u_curr s_T =
      Optimization.metricProj (jointFeasibleSet P U_block)
        (u_curr - η • assembleEucl P fun i ↦
          g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
            (Optimization.metricProj (jointFeasibleSet P U_block)
              (toEucl fun l ↦ s_T (i, l))))) := rfl

/-- Mismatch bound between the exact-local-substitution gradient estimate and `globalCoordMap`. -/
theorem norm_exactLocalGrad_sub_globalCoordMap_le {N d : ℕ} (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hcl : ∀ i, IsClosed (U_block i)) (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_T : Fin N × Fin d → ℝ) :
    let U := jointFeasibleSet P U_block
    let g_hat := assembleEucl P fun i ↦
      g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
        (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l))))
    ‖g_hat - globalCoordMap P g_block u_curr‖ ≤
      maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ := by
  intro U g_hat
  have hsq :
      ‖g_hat - globalCoordMap P g_block u_curr‖ ^ 2 ≤
        (maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖) ^ 2 := by
    have hdiff :
        g_hat - globalCoordMap P g_block u_curr =
          assembleEucl P fun i ↦
            g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
              (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l)))) - g_block i u_curr := by
      dsimp only [g_hat]; rw [globalCoordMap_def, assembleEucl_sub]
    have hstack :
        ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ ^ 2 =
          ∑ i : Fin N, ‖(toEucl fun l ↦ s_T (i, l)) - u_curr‖ ^ 2 := by
      rw [norm_toEucl_sq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : (toEucl fun l ↦ s_T (i, l)) - u_curr =
          toEucl fun l ↦ s_T (i, l) - u_curr.ofLp l := by
        ext l; rfl
      rw [h1, norm_toEucl_sq]; rfl
    rw [hdiff, norm_assembleEucl_sq, mul_pow, hstack, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hblock :
        ‖g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
            (Optimization.metricProj U (toEucl fun l ↦ s_T (i, l)))) - g_block i u_curr‖ ≤
          maxBlockLip L_block * ‖(toEucl fun l ↦ s_T (i, l)) - u_curr‖ :=
      (norm_blockMap_exactLocalSub_sub_le P hcl hconv g_block L_block hL_nonneg hLip i hu _).trans
        (mul_le_mul_of_nonneg_right (le_maxBlockLip hL_nonneg i) (norm_nonneg _))
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hblock 2
  have h1 : 0 ≤ ‖g_hat - globalCoordMap P g_block u_curr‖ := norm_nonneg _
  have h2 : 0 ≤ maxBlockLip L_block * ‖toEucl (s_T - consensusStack N u_curr.ofLp)‖ :=
    mul_nonneg (maxBlockLip_nonneg L_block) (norm_nonneg _)
  nlinarith

/-- **Theorem 3 under exact local substitution (`thm:suffdec_conf`,
`rem:exact_local_substitution`)**: Replacing $\bar s_i^{k,T}$ by $\check s_i^{k,T}$
(`exactLocalOuterStep`) preserves the one-step perturbed Lyapunov descent inequality with the
exact same constants $\tilde c_u, c_s, \tilde C_e$. -/
theorem perturbed_one_step_descent_exactLocalSub {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (_hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (_hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    let u_next := exactLocalOuterStep P U_block g_block η u_curr s_next
    let e_T := s_next - consensusStack N u_curr.ofLp
    lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
        descentCs T σ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 +
        descentTildeCe ε L_blk τ κ_s * ‖toEucl e_T‖ ^ 2 := by
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
  let g_hat := assembleEucl P fun i ↦
    g_block i (exactLocalSub P i (toBlockEucl P i u_curr)
      (Optimization.metricProj (jointFeasibleSet P U_block) (toEucl fun l ↦ s_next (i, l))))
  have hmismatch := norm_exactLocalGrad_sub_globalCoordMap_le P hcl hconv
    g_block L_block hL_nonneg hLip hu s_next
  exact perturbed_descent_of_grad_mismatch P hσ hne hcomp hconv g_block L_block
    hF_diff hF_grad hF_lip T hη hε hτ hκ hu s_curr g_hat hmismatch

/-! ### Pointwise sufficient decrease (`cor:pointwise_descent`, `eq:pointwise_absorb`) -/

private lemma pointwise_descent_of_perturbed {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1) {T : ℕ} (hT : 1 ≤ T)
    (F : EuclideanSpace ℝ (Fin d) → ℝ) {η L_g ε τ κ_s L_blk : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (u_curr u_next : EuclideanSpace ℝ (Fin d)) (s_curr : Fin N × Fin d → ℝ)
    (hdesc :
      let σ := dliContractionFactor G P α
      let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
      let e_T := s_next - consensusStack N u_curr.ofLp
      lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
        lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
          descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
          descentCs T σ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 +
          descentTildeCe ε L_blk τ κ_s * ‖toEucl e_T‖ ^ 2) :
    let σ := dliContractionFactor G P α
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
        pointwiseCsPlus T σ ε L_blk τ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 := by
  intro σ s_next
  have heT := norm_terminal_error_le_ratio_mul_sub G P hσ hT u_curr s_curr
  have heT_sq :
      ‖toEucl (s_next - consensusStack N u_curr.ofLp)‖ ^ 2 ≤
        (σ ^ T / (1 - σ ^ T)) ^ 2 * ‖toEucl s_next - toEucl s_curr‖ ^ 2 := by
    rw [← mul_pow, ← toEucl_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) heT 2
  have hce_nonneg : 0 ≤ descentTildeCe ε L_blk τ κ_s :=
    descentTildeCe_nonneg hε.le L_blk hτ.le hκ.le
  have hpen := mul_le_mul_of_nonneg_left heT_sq hce_nonneg
  rw [pointwiseCsPlus_def]
  linarith

/-- **Corollary 2 (`cor:pointwise_descent`, Pointwise sufficient decrease)**: Combining Theorem 3
(`thm:suffdec_conf`) with the estimator-increment bound (`eq:eT_deltas_bound`) eliminates the
terminal inner-loop error term and gives
$\Psi(u^{k+1}, \mathbf s^{k+1,0}) \le \Psi(u^k, \mathbf s^{k,0}) - \tilde c_u \|\Delta u^k\|_2^2
- c_s^+(T) \|\Delta \mathbf s^k\|_2^2$. -/
theorem pointwise_one_step_descent {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    (_hcs_plus : 0 < pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    let u_next := decentralizedOuterStep P U_block g_block η u_curr s_next
    lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
        pointwiseCsPlus T σ ε L_blk τ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 :=
  pointwise_descent_of_perturbed P hσ hT F hε hτ hκ u_curr _ s_curr
    (perturbed_one_step_descent P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu hu s_curr)

/-- **Corollary 2 under exact local substitution (`cor:pointwise_descent`,
`rem:exact_local_substitution`)**: Pointwise sufficient decrease holds with the exact same
moduli $\tilde c_u$ and $c_s^+(T)$ under `exactLocalOuterStep`. -/
theorem pointwise_one_step_descent_exactLocalSub {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    (_hcs_plus : 0 < pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
    {u_curr : EuclideanSpace ℝ (Fin d)} (hu : u_curr ∈ jointFeasibleSet P U_block)
    (s_curr : Fin N × Fin d → ℝ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let s_next := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i u_curr).ofLp) s_curr
    let u_next := exactLocalOuterStep P U_block g_block η u_curr s_next
    lyapunovPsiReal F κ_s u_next (toEucl s_next) ≤
      lyapunovPsiReal F κ_s u_curr (toEucl s_curr) -
        descentTildeCu N η L_g ε τ κ_s * ‖u_next - u_curr‖ ^ 2 -
        pointwiseCsPlus T σ ε L_blk τ κ_s * ‖toEucl s_next - toEucl s_curr‖ ^ 2 :=
  pointwise_descent_of_perturbed P hσ hT F hε hτ hκ u_curr _ s_curr
    (perturbed_one_step_descent_exactLocalSub P hσ hne hcomp hconv g_block L_block
      hL_nonneg hLip hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu hu s_curr)

/-- **Combined Euclidean sufficient decrease along `coupledOuterIterate` (`cor:pointwise_descent`,
Appendix C.3)**: When $\tilde c_u > 0$ and $c_s^+(T) > 0$, there exists
$\mu = \min\{\tilde c_u, c_s^+(T)\} > 0$ such that along $\xi^k = (u^k, \mathbf s^{k,0})$,
$\Psi(\xi^{k+1}) + \mu (\|u^{k+1} - u^k\|_2^2 + \|\mathbf s^{k+1,0} - \mathbf s^{k,0}\|_2^2) \le
\Psi(\xi^k)$ and $\Psi(\xi^{k+1}) + \mu \|\xi^{k+1} - \xi^k\|^2 \le \Psi(\xi^k)$. -/
theorem exists_pointwise_sufficient_decrease_traj {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    (hcs_plus : 0 < pointwiseCsPlus T (dliContractionFactor G P α) ε (maxBlockLip L_block) τ κ_s)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ) :
    let traj := coupledOuterIterate G P U_block g_block α η T u₀ s₀
    let ξ : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin N × Fin d) :=
      fun k ↦ (assembleEucl P (traj k).1, toEucl (traj k).2)
    ∃ μ : ℝ, 0 < μ ∧
      (∀ k : ℕ,
        lyapunovPsiReal F κ_s (ξ (k + 1)).1 (ξ (k + 1)).2 +
            μ * (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2) ≤
          lyapunovPsiReal F κ_s (ξ k).1 (ξ k).2) ∧
      (∀ k : ℕ,
        lyapunovPsiReal F κ_s (ξ (k + 1)).1 (ξ (k + 1)).2 + μ * ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
          lyapunovPsiReal F κ_s (ξ k).1 (ξ k).2) := by
  intro traj ξ
  let σ := dliContractionFactor G P α
  let L_blk := maxBlockLip L_block
  let μ := min (descentTildeCu N η L_g ε τ κ_s) (pointwiseCsPlus T σ ε L_blk τ κ_s)
  have hμ_pos : 0 < μ := lt_min hcu hcs_plus
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hstep_sq : ∀ k : ℕ,
      lyapunovPsiReal F κ_s (ξ (k + 1)).1 (ξ (k + 1)).2 +
          μ * (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2) ≤
        lyapunovPsiReal F κ_s (ξ k).1 (ξ k).2 := by
    intro k
    have huk_mem : (ξ k).1 ∈ jointFeasibleSet P U_block :=
      coupledOuterIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
    have hu_eq : (fun i ↦ (toBlockEucl P i (ξ k).1).ofLp) = (fun i ↦ ((traj k).1 i).ofLp) := by
      ext i r; simp [ξ]
    have hnext_u : (ξ (k + 1)).1 =
        decentralizedOuterStep P U_block g_block η (ξ k).1
          (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (ξ k).1).ofLp) (traj k).2) := by
      dsimp only [ξ, traj]
      rw [coupledOuterIterate_succ]
      dsimp only
      rw [assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep P hne hcl hconv, hu_eq]
    have hnext_s : (ξ (k + 1)).2 =
        toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (ξ k).1).ofLp) (traj k).2) := by
      dsimp only [ξ, traj]
      rw [coupledOuterIterate_succ]
      dsimp only
      rw [hu_eq]
    have hpt := pointwise_one_step_descent P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu hcs_plus huk_mem (traj k).2
    dsimp only at hpt
    rw [← hnext_u, ← hnext_s] at hpt
    have h1 : μ * ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 ≤
        descentTildeCu N η L_g ε τ κ_s * ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : μ * ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 ≤
        pointwiseCsPlus T σ ε L_blk τ κ_s * ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    linarith
  refine ⟨μ, hμ_pos, hstep_sq, fun k ↦ ?_⟩
  have hprod_le :
      ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
        ‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2 := by
    rw [Prod.norm_def, max_def]
    split_ifs
    · exact le_add_of_nonneg_left (sq_nonneg _)
    · exact le_add_of_nonneg_right (sq_nonneg _)
  have hmul_le :
      μ * ‖ξ (k + 1) - ξ k‖ ^ 2 ≤
        μ * (‖(ξ (k + 1)).1 - (ξ k).1‖ ^ 2 + ‖(ξ (k + 1)).2 - (ξ k).2‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hprod_le hμ_pos.le
  linarith [hstep_sq k]

/-! ### Estimator $\ell_2$-gain (`lem:l2_gain`) and summed absorption (`cor:absorption`) -/

/-- **Lemma 3 (`lem:l2_gain`, Estimator $\ell_2$-gain)**: For any warm-started D+LI sequence
with $\sigma < 1$, $T \ge 1$, and $\nu > 0$,
$\sum_{k=0}^{K-1} \|\mathbf e^{k,T}\|_2^2 \le (1 + \nu)\frac{\sigma^{2T}}{1 - \sigma^{2T}}
\|\mathbf e^{0,0}\|_2^2 + \Gamma_e(T, \nu)\sum_{k=0}^{K-1}\|\Delta u^k\|_2^2$. -/
theorem estimator_l2_gain_bound {N d : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {T : ℕ} (hT : 1 ≤ T) (u : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ)
    (s₀ : Fin N × Fin d → ℝ) {ν : ℝ} (hν : 0 < ν) (K : ℕ) :
    let σ := dliContractionFactor G P α
    let s := dliOuterRun G P α T u s₀
    let e₀ : ℕ → ℝ := fun k ↦ ‖toEucl (s k - consensusStack N (assembleVec P (u k)))‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun G P α T (u k) (s k) - consensusStack N (assembleVec P (u k)))‖
    let du : ℕ → ℝ := fun k ↦
      ‖toEucl (assembleVec P (u (k + 1)) - assembleVec P (u k))‖
    ∑ k ∈ Finset.range K, (eT k) ^ 2 ≤
      (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * (e₀ 0) ^ 2 +
        estimatorL2Gain N T σ ν * ∑ k ∈ Finset.range K, (du k) ^ 2 :=
  sum_sq_le_estimatorL2Gain hT (dliContractionFactor_nonneg G P α) hσ hν
    (fun _ ↦ norm_nonneg _)
    (fun k ↦ outer_step_iss G P α T (u k) (assembleVec P (u (k + 1))) (dliOuterRun G P α T u s₀ k))
    (fun k ↦ inner_contraction_T G P α T (u k) (dliOuterRun G P α T u s₀ k)) K

/-- **Corollary 3 (`cor:absorption`, Finite-horizon summed absorption)**: Summing Theorem 3
(`thm:suffdec_conf`) and substituting Lemma 3 (`lem:l2_gain`) yields, for every $\nu > 0$ and
$K \in \mathbb N$,
$\sum_{k=0}^{K-1} ((\tilde c_u - \tilde C_e \Gamma_e(T, \nu)) \|\Delta u^k\|_2^2 +
c_s \|\Delta \mathbf s^k\|_2^2) \le \Psi(\xi^0) - \Psi(\xi^K) + \tilde C_e (1 + \nu)
\frac{\sigma^{2T}}{1 - \sigma^{2T}} \|\mathbf e^{0,0}\|_2^2$. -/
theorem summed_absorption_bound {N d : ℕ} {G : SimpleGraph (Fin N)} [DecidableRel G.Adj]
    (P : SelectorPartition N d) {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    {u₀ : ∀ i : Fin N, EuclideanSpace ℝ (Fin (P.blockDim i))}
    (hu₀ : ∀ i, u₀ i ∈ U_block i) (s₀ : Fin N × Fin d → ℝ)
    {ν : ℝ} (hν : 0 < ν) (K : ℕ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let cTildeU := descentTildeCu N η L_g ε τ κ_s
    let cs := descentCs T σ κ_s
    let cTildeE := descentTildeCe ε L_blk τ κ_s
    let traj := coupledOuterIterate G P U_block g_block α η T u₀ s₀
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ assembleEucl P (traj k).1
    let s : ℕ → EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ toEucl (traj k).2
    let e₀_init := ‖toEucl (s₀ - consensusStack N (u 0).ofLp)‖
    ∑ k ∈ Finset.range K,
        ((cTildeU - cTildeE * estimatorL2Gain N T σ ν) * ‖u (k + 1) - u k‖ ^ 2 +
          cs * ‖s (k + 1) - s k‖ ^ 2) ≤
      lyapunovPsiReal F κ_s (u 0) (s 0) - lyapunovPsiReal F κ_s (u K) (s K) +
        cTildeE * (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * e₀_init ^ 2 := by
  intro σ L_blk cTildeU cs cTildeE traj u s e₀_init
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  let u_blk : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ := fun k i ↦ ((traj k).1 i).ofLp
  let e₀ : ℕ → ℝ := fun k ↦
    ‖toEucl ((traj k).2 - consensusStack N (assembleVec P (u_blk k)))‖
  let eT : ℕ → ℝ := fun k ↦
    ‖toEucl (dliInnerRun G P α T (u_blk k) (traj k).2 -
      consensusStack N (assembleVec P (u_blk k)))‖
  let du : ℕ → ℝ := fun k ↦ ‖u (k + 1) - u k‖
  let ds : ℕ → ℝ := fun k ↦ ‖s (k + 1) - s k‖
  let psi : ℕ → ℝ := fun k ↦ lyapunovPsiReal F κ_s (u k) (s k)
  have hrec : ∀ k, e₀ (k + 1) ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * du k := by
    intro k
    have hs_succ : (traj (k + 1)).2 = dliInnerRun G P α T (u_blk k) (traj k).2 := rfl
    have hdu_eq : du k = ‖toEucl (assembleVec P (u_blk (k + 1)) - assembleVec P (u_blk k))‖ := rfl
    dsimp only [e₀]
    rw [hs_succ, hdu_eq]
    exact outer_step_iss G P α T (u_blk k) (assembleVec P (u_blk (k + 1))) (traj k).2
  have hT_le : ∀ k, eT k ≤ σ ^ T * e₀ k := fun k ↦
    inner_contraction_T G P α T (u_blk k) (traj k).2
  have hdesc : ∀ k, psi (k + 1) ≤ psi k - cTildeU * (du k) ^ 2 - cs * (ds k) ^ 2 +
      cTildeE * (eT k) ^ 2 := by
    intro k
    have huk_mem : u k ∈ jointFeasibleSet P U_block :=
      coupledOuterIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
    have hu_eq : (fun i ↦ (toBlockEucl P i (u k)).ofLp) = u_blk k := by
      ext i r; simp [u, u_blk]
    have hnext_u : u (k + 1) =
        decentralizedOuterStep P U_block g_block η (u k)
          (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2) := by
      dsimp only [u, traj]
      rw [coupledOuterIterate_succ]
      dsimp only
      rw [assembleEucl_decentralizedOuterBlockStep_eq_decentralizedOuterStep P hne hcl hconv, hu_eq]
    have hnext_s : s (k + 1) =
        toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2) := by
      dsimp only [s, traj]
      rw [coupledOuterIterate_succ]
      dsimp only
      rw [hu_eq]
    have hstep := perturbed_one_step_descent P hσ hne hcomp hconv g_block L_block hL_nonneg hLip
      hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu huk_mem (traj k).2
    dsimp only at hstep
    have heT_eq :
        dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2 -
          consensusStack N (u k).ofLp =
        dliInnerRun G P α T (u_blk k) (traj k).2 -
          consensusStack N (assembleVec P (u_blk k)) := by
      rw [hu_eq]; rfl
    dsimp only [psi, du, ds, eT]
    rw [hnext_u, hnext_s, ← heT_eq]
    exact hstep
  have hsum := sum_perturbed_descent_le_of_estimatorL2Gain hT
    (dliContractionFactor_nonneg G P α) hσ hν
    (descentTildeCe_nonneg hε.le L_blk hτ.le hκ.le)
    (fun _ ↦ norm_nonneg _) hrec hT_le hdesc K
  have he0_eq : e₀ 0 = e₀_init := rfl
  simpa only [he0_eq] using hsum

/-- **Corollary 3 (`cor:absorption`, Round-budget threshold `eq:T_min_abs`)**: For $N \ge 1$ and
any $T \ge T_{\min}^{\mathrm{abs}}(\nu)$, the summed-absorption condition
$\tilde C_e\,\Gamma_e(T, \nu) < \tilde c_u$ holds, so both descent coefficients in
`summed_absorption_bound` are strictly positive. -/
theorem summed_absorption_of_ge_minAbsorptionRounds {N d : ℕ} (hN : 1 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (P : SelectorPartition N d)
    {α : ℝ} (hσ : dliContractionFactor G P α < 1)
    (L_block : Fin N → ℝ) {η L_g ε τ κ_s ν : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s) (hν : 0 < ν)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    {T : ℕ}
    (hT : minAbsorptionRounds N (dliContractionFactor G P α) ν
      (descentTildeCe ε (maxBlockLip L_block) τ κ_s)
      (descentTildeCu N η L_g ε τ κ_s) ≤ T) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let cTildeU := descentTildeCu N η L_g ε τ κ_s
    let cTildeE := descentTildeCe ε L_blk τ κ_s
    0 < cTildeU - cTildeE * estimatorL2Gain N T σ ν ∧ 0 < descentCs T σ κ_s := by
  intro σ L_blk cTildeU cTildeE
  have hσ₀ : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hT1 : 1 ≤ T := (one_le_minAbsorptionRounds _ _ _ _ _).trans hT
  have habs := mul_estimatorL2Gain_lt_of_ge_minAbsorptionRounds hN hσ₀ hσ hν
    (descentTildeCe_pos hε.le L_blk hτ hκ) hcu hT
  exact ⟨sub_pos.mpr habs, descentCs_pos hT1 hσ₀ hσ hκ⟩

/-! ### Exact-local-substitution trajectory, Theorem 2, and Corollary 3
(`rem:exact_local_substitution`) -/

/-- Coupled two-time-scale outer trajectory under exact local block substitution
(`eq:exact_local_substitution`, `rem:exact_local_substitution`). -/
noncomputable def exactLocalCoupledIterate {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin N × Fin d → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × (Fin N × Fin d → ℝ)
  | 0 => (u₀, s₀)
  | k + 1 =>
    let st := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀ k
    let s_T := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i st.1).ofLp) st.2
    (exactLocalOuterStep P U_block g_block η st.1 s_T, s_T)

@[simp]
theorem exactLocalCoupledIterate_zero {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin N × Fin d → ℝ) :
    exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀ 0 = (u₀, s₀) := rfl

@[simp]
theorem exactLocalCoupledIterate_succ {N d : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : SelectorPartition N d)
    (U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i))))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (s₀ : Fin N × Fin d → ℝ) (k : ℕ) :
    exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀ (k + 1) =
      let st := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀ k
      let s_T := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i st.1).ofLp) st.2
      (exactLocalOuterStep P U_block g_block η st.1 s_T, s_T) := rfl

/-- Feasibility preservation along `exactLocalCoupledIterate` when `u₀ ∈ jointFeasibleSet`. -/
theorem exactLocalCoupledIterate_mem_jointFeasibleSet {N d : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (P : SelectorPartition N d)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcl : ∀ i, IsClosed (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (α η : ℝ) (T : ℕ)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ jointFeasibleSet P U_block)
    (s₀ : Fin N × Fin d → ℝ) (k : ℕ) :
    (exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀ k).1 ∈
      jointFeasibleSet P U_block := by
  induction k with
  | zero => exact hu₀
  | succ k _ =>
    rw [exactLocalCoupledIterate_succ]
    dsimp only
    rw [exactLocalOuterStep_def]
    exact Optimization.metricProj_mem (jointFeasibleSet_nonempty P hne)
      (jointFeasibleSet_isClosed P hcl) (jointFeasibleSet_convex P hconv) _

/-- **Theorem 2 under exact local substitution (`thm:small_gain_2ts`,
`rem:exact_local_substitution`)**: Under exact local block substitution $\check s_i^{k,T}$
(`exactLocalCoupledIterate`), the inner contraction, contractive error recursion, explicit
finite-`k` error bounds, and asymptotic `limsup` tracking bounds of `small_gain_2ts` remain valid
with the exact same small-gain factor $q_T$. -/
theorem small_gain_2ts_exactLocalSub {N d : ℕ} (hN : 2 ≤ N)
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] (hG : G.Connected)
    (P : SelectorPartition N d) {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : ∀ i : Fin N, α * (lapMatrix_isHermitian G).eigenvalues i < 1)
    {T : ℕ} (hT : 1 ≤ T) {η : ℝ} (hη : 0 < η)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ jointFeasibleSet P U_block)
    (s₀ : Fin N × Fin d → ℝ)
    (hq : smallGainFactor N T (dliContractionFactor G P α) η (maxBlockLip L_block) < 1) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let G_max := maxCoordMapNorm (jointFeasibleSet P U_block) (globalCoordMap P g_block)
    let q_T := smallGainFactor N T σ η L_blk
    let traj := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀
    let e₀ : ℕ → ℝ := fun k ↦ ‖toEucl ((traj k).2 - consensusStack N (traj k).1.ofLp)‖
    let eT : ℕ → ℝ := fun k ↦
      ‖toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (traj k).1).ofLp) (traj k).2 -
        consensusStack N (traj k).1.ofLp)‖
    σ < 1 ∧ σ ^ T < 1 ∧
      (∀ k : ℕ, e₀ (k + 1) ≤ q_T * e₀ k + Real.sqrt (N : ℝ) * η * G_max) ∧
      (∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup e₀ Filter.atTop ≤ Real.sqrt (N : ℝ) * η * G_max / (1 - q_T) ∧
      (∀ k : ℕ, eT k ≤ σ ^ T * q_T ^ k * e₀ 0 +
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T)) ∧
      Filter.limsup eT Filter.atTop ≤
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T / (1 - q_T) := by
  intro σ L_blk G_max q_T traj e₀ eT
  have hσ_nonneg : 0 ≤ σ := dliContractionFactor_nonneg G P α
  have hσ_lt : σ < 1 := dliContractionFactor_lt_one hN hG P hα₀ hα₁
  have hT0 : T ≠ 0 := by omega
  have hσT_lt : σ ^ T < 1 := pow_lt_one₀ hσ_nonneg hσ_lt hT0
  let U := jointFeasibleSet P U_block
  have hU_ne : U.Nonempty := jointFeasibleSet_nonempty P hne
  have hU_comp : IsCompact U := jointFeasibleSet_isCompact P hcomp
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hU_cl : IsClosed U := hU_comp.isClosed
  have hU_conv : Convex ℝ U := jointFeasibleSet_convex P hconv
  have hg_cont : ContinuousOn (globalCoordMap P g_block) U :=
    (lipschitzOnWith_globalCoordMap P g_block U L_block hLip).continuousOn
  have hG_nonneg : 0 ≤ G_max := maxCoordMapNorm_nonneg hU_ne hU_comp hg_cont
  have hL_blk_nonneg : 0 ≤ L_blk := maxBlockLip_nonneg L_block
  have hq_nonneg : 0 ≤ q_T := smallGainFactor_nonneg N T hσ_nonneg hη.le hL_blk_nonneg
  have hu_asm : ∀ v : EuclideanSpace ℝ (Fin d),
      assembleVec P (fun i ↦ (toBlockEucl P i v).ofLp) = v.ofLp :=
    fun v ↦ congrArg WithLp.ofLp (assembleEucl_toBlockEucl P v)
  let du : ℕ → ℝ := fun k ↦ ‖(traj (k + 1)).1 - (traj k).1‖
  have hrec : ∀ k, e₀ (k + 1) ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * du k := by
    intro k
    have hnext_s : (traj (k + 1)).2 =
        dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (traj k).1).ofLp) (traj k).2 := rfl
    have hdu_eq : du k =
        ‖toEucl ((traj (k + 1)).1.ofLp -
          assembleVec P fun i ↦ (toBlockEucl P i (traj k).1).ofLp)‖ := by
      rw [hu_asm]; rfl
    have h0_eq :
        ‖toEucl ((traj k).2 - consensusStack N (traj k).1.ofLp)‖ =
          ‖toEucl ((traj k).2 -
            consensusStack N (assembleVec P fun i ↦ (toBlockEucl P i (traj k).1).ofLp))‖ := by
      rw [hu_asm]
    dsimp only [e₀]
    rw [hnext_s, hdu_eq, h0_eq]
    exact outer_step_iss G P α T (fun i ↦ (toBlockEucl P i (traj k).1).ofLp)
      (traj (k + 1)).1.ofLp (traj k).2
  have hT_le : ∀ k, eT k ≤ σ ^ T * e₀ k := by
    intro k
    have h0_eq : e₀ k =
        ‖toEucl ((traj k).2 -
          consensusStack N (assembleVec P fun i ↦ (toBlockEucl P i (traj k).1).ofLp))‖ := by
      rw [hu_asm]
    have hT_eq : eT k =
        ‖toEucl (dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (traj k).1).ofLp) (traj k).2 -
          consensusStack N (assembleVec P fun i ↦ (toBlockEucl P i (traj k).1).ofLp))‖ := by
      rw [hu_asm]
    rw [hT_eq, h0_eq]
    exact inner_contraction_T G P α T (fun i ↦ (toBlockEucl P i (traj k).1).ofLp) (traj k).2
  have hdu : ∀ k, du k ≤ η * (G_max + L_blk * eT k) := by
    intro k
    let uk := (traj k).1
    let sTk := dliInnerRun G P α T (fun i ↦ (toBlockEucl P i uk).ofLp) (traj k).2
    have huk_mem : uk ∈ U :=
      exactLocalCoupledIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
    let g_hat := assembleEucl P fun i ↦
      g_block i (exactLocalSub P i (toBlockEucl P i uk)
        (Optimization.metricProj U (toEucl fun l ↦ sTk (i, l))))
    have hnext : (traj (k + 1)).1 = Optimization.metricProj U (uk - η • g_hat) := rfl
    have hproj : ‖(traj (k + 1)).1 - uk‖ ≤ η * ‖g_hat‖ := by
      have h1 := (Optimization.lipschitzWith_one_metricProj U).dist_le_mul (uk - η • g_hat) uk
      rwa [← hnext, dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
        Optimization.metricProj_eq_self huk_mem, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hη.le] at h1
    have hghat : ‖g_hat‖ ≤ G_max + L_blk * eT k := by
      have htri :
          ‖g_hat‖ ≤ ‖globalCoordMap P g_block uk‖ + ‖g_hat - globalCoordMap P g_block uk‖ := by
        simpa [add_sub_cancel] using norm_add_le (globalCoordMap P g_block uk)
          (g_hat - globalCoordMap P g_block uk)
      have hm := norm_exactLocalGrad_sub_globalCoordMap_le P hcl hconv g_block L_block
        hL_nonneg hLip huk_mem sTk
      exact htri.trans (add_le_add (norm_le_maxCoordMapNorm hU_comp hg_cont huk_mem) hm)
    exact hproj.trans (mul_le_mul_of_nonneg_left hghat hη.le)
  obtain ⟨hstep, _, _, he0_ls, _, _, heT_ls⟩ :=
    smallGainFactor_recurrence_bound_and_limsup hσ_nonneg hη.le hL_blk_nonneg hG_nonneg hq
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hrec hT_le hdu
  have he0_fin :
      ∀ k : ℕ, e₀ k ≤ q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T) :=
    affine_recurrence_const_bound hq_nonneg hq hstep
  have heT_fin :
      ∀ k : ℕ, eT k ≤ σ ^ T * q_T ^ k * e₀ 0 +
        Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T) := by
    intro k
    calc eT k ≤ σ ^ T * e₀ k := hT_le k
      _ ≤ σ ^ T * (q_T ^ k * e₀ 0 + Real.sqrt (N : ℝ) * η * G_max * (1 - q_T ^ k) / (1 - q_T)) :=
        mul_le_mul_of_nonneg_left (he0_fin k) (pow_nonneg hσ_nonneg T)
      _ = σ ^ T * q_T ^ k * e₀ 0 +
            Real.sqrt (N : ℝ) * η * G_max * σ ^ T * (1 - q_T ^ k) / (1 - q_T) := by ring
  exact ⟨hσ_lt, hσT_lt, hstep, he0_fin, he0_ls, heT_fin, heT_ls⟩

/-- **Corollary 3 under exact local substitution (`cor:absorption`,
`rem:exact_local_substitution`)**: The finite-horizon summed absorption inequality of
`summed_absorption_bound` remains valid with the exact same constants along
`exactLocalCoupledIterate`. -/
theorem summed_absorption_bound_exactLocalSub {N d : ℕ} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] (P : SelectorPartition N d) {α : ℝ}
    (hσ : dliContractionFactor G P α < 1)
    {U_block : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (P.blockDim i)))}
    (hne : ∀ i, (U_block i).Nonempty) (hcomp : ∀ i, IsCompact (U_block i))
    (hconv : ∀ i, Convex ℝ (U_block i))
    (g_block : ∀ i : Fin N, EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (P.blockDim i)))
    (L_block : Fin N → ℝ) (hL_nonneg : ∀ i, 0 ≤ L_block i)
    (hLip : ∀ i, ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖g_block i x - g_block i y‖ ≤ L_block i * ‖x - y‖)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {L_g : ℝ}
    (hF_diff : ∀ u ∈ jointFeasibleSet P U_block, DifferentiableAt ℝ F u)
    (hF_grad : ∀ u ∈ jointFeasibleSet P U_block, ∇ F u = globalCoordMap P g_block u)
    (hF_lip : ∀ x ∈ jointFeasibleSet P U_block, ∀ y ∈ jointFeasibleSet P U_block,
      ‖∇ F x - ∇ F y‖ ≤ L_g * ‖x - y‖)
    {T : ℕ} (hT : 1 ≤ T) {η ε τ κ_s : ℝ} (hη : 0 < η) (hε : 0 < ε) (hτ : 0 < τ) (hκ : 0 < κ_s)
    (hcu : 0 < descentTildeCu N η L_g ε τ κ_s)
    {u₀ : EuclideanSpace ℝ (Fin d)} (hu₀ : u₀ ∈ jointFeasibleSet P U_block)
    (s₀ : Fin N × Fin d → ℝ) {ν : ℝ} (hν : 0 < ν) (K : ℕ) :
    let σ := dliContractionFactor G P α
    let L_blk := maxBlockLip L_block
    let cTildeU := descentTildeCu N η L_g ε τ κ_s
    let cs := descentCs T σ κ_s
    let cTildeE := descentTildeCe ε L_blk τ κ_s
    let traj := exactLocalCoupledIterate G P U_block g_block α η T u₀ s₀
    let u : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ (traj k).1
    let s : ℕ → EuclideanSpace ℝ (Fin N × Fin d) := fun k ↦ toEucl (traj k).2
    let e₀_init := ‖toEucl (s₀ - consensusStack N u₀.ofLp)‖
    ∑ k ∈ Finset.range K,
        ((cTildeU - cTildeE * estimatorL2Gain N T σ ν) * ‖u (k + 1) - u k‖ ^ 2 +
          cs * ‖s (k + 1) - s k‖ ^ 2) ≤
      lyapunovPsiReal F κ_s (u 0) (s 0) - lyapunovPsiReal F κ_s (u K) (s K) +
        cTildeE * (1 + ν) * (σ ^ (2 * T) / (1 - σ ^ (2 * T))) * e₀_init ^ 2 := by
  intro σ L_blk cTildeU cs cTildeE traj u s e₀_init
  have hcl : ∀ i, IsClosed (U_block i) := fun i ↦ (hcomp i).isClosed
  have hu_asm : ∀ v : EuclideanSpace ℝ (Fin d),
      assembleVec P (fun i ↦ (toBlockEucl P i v).ofLp) = v.ofLp :=
    fun v ↦ congrArg WithLp.ofLp (assembleEucl_toBlockEucl P v)
  let u_blk : ℕ → ∀ i : Fin N, Fin (P.blockDim i) → ℝ := fun k i ↦ (toBlockEucl P i (u k)).ofLp
  let e₀ : ℕ → ℝ := fun k ↦
    ‖toEucl ((traj k).2 - consensusStack N (assembleVec P (u_blk k)))‖
  let eT : ℕ → ℝ := fun k ↦
    ‖toEucl (dliInnerRun G P α T (u_blk k) (traj k).2 -
      consensusStack N (assembleVec P (u_blk k)))‖
  let du : ℕ → ℝ := fun k ↦ ‖u (k + 1) - u k‖
  let ds : ℕ → ℝ := fun k ↦ ‖s (k + 1) - s k‖
  let psi : ℕ → ℝ := fun k ↦ lyapunovPsiReal F κ_s (u k) (s k)
  have hrec : ∀ k, e₀ (k + 1) ≤ σ ^ T * e₀ k + Real.sqrt (N : ℝ) * du k := by
    intro k
    have hs_succ : (traj (k + 1)).2 = dliInnerRun G P α T (u_blk k) (traj k).2 := rfl
    have hdu_eq : du k =
        ‖toEucl (assembleVec P (u_blk (k + 1)) - assembleVec P (u_blk k))‖ := by
      simp [du, u_blk, hu_asm]; rfl
    dsimp only [e₀]
    rw [hs_succ, hdu_eq]
    exact outer_step_iss G P α T (u_blk k) (assembleVec P (u_blk (k + 1))) (traj k).2
  have hT_le : ∀ k, eT k ≤ σ ^ T * e₀ k := fun k ↦
    inner_contraction_T G P α T (u_blk k) (traj k).2
  have hdesc : ∀ k, psi (k + 1) ≤ psi k - cTildeU * (du k) ^ 2 - cs * (ds k) ^ 2 +
      cTildeE * (eT k) ^ 2 := by
    intro k
    have huk_mem : u k ∈ jointFeasibleSet P U_block :=
      exactLocalCoupledIterate_mem_jointFeasibleSet G P hne hcl hconv g_block α η T hu₀ s₀ k
    have hstep := perturbed_one_step_descent_exactLocalSub P hσ hne hcomp hconv g_block L_block
      hL_nonneg hLip hF_diff hF_grad hF_lip hT hη hε hτ hκ hcu huk_mem (traj k).2
    dsimp only at hstep
    have heT_eq :
        dliInnerRun G P α T (fun i ↦ (toBlockEucl P i (u k)).ofLp) (traj k).2 -
          consensusStack N (u k).ofLp =
        dliInnerRun G P α T (u_blk k) (traj k).2 -
          consensusStack N (assembleVec P (u_blk k)) := by
      rw [show (fun i ↦ (toBlockEucl P i (u k)).ofLp) = u_blk k from rfl, hu_asm]
    dsimp only [psi, du, ds, eT]
    change lyapunovPsiReal F κ_s (traj (k + 1)).1 (toEucl (traj (k + 1)).2) ≤ _
    dsimp only [traj]
    rw [exactLocalCoupledIterate_succ]
    dsimp only
    rw [← heT_eq]
    exact hstep
  have hsum := sum_perturbed_descent_le_of_estimatorL2Gain hT
    (dliContractionFactor_nonneg G P α) hσ hν
    (descentTildeCe_nonneg hε.le L_blk hτ.le hκ.le)
    (fun _ ↦ norm_nonneg _) hrec hT_le hdesc K
  have he0_eq : e₀ 0 = e₀_init := by
    dsimp only [e₀, e₀_init, u_blk, u, traj]
    rw [exactLocalCoupledIterate_zero, hu_asm]
  simpa only [he0_eq] using hsum

end Papers.arxiv_2609_10201
