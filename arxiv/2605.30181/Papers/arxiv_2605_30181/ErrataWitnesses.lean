module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Thomas Wang, Chi-Kwong Li,
   Lek-Heng Lim, "Generalized matrix nearness problems II", arXiv:2605.30181,
   https://arxiv.org/abs/2605.30181. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30181.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Concrete Counterexamples for Source Discrepancies in `arXiv:2605.30181v1`

This module provides compiling Lean 4 counterexamples on genuine matrix carriers satisfying every
standing assumption of Wang, Li, and Lim (*Generalized matrix nearness problems II*,
`arXiv:2605.30181v1`) for the three source discrepancies documented in
`README.md#formalization-notes`:

1. **Proposition 3.5 & Corollary 3.6**: on
   `p = Fin 2`, `A = S`, `B₁ = B₂ = C₁ = C₂ = I₂`, `λ = -1`, where
   `S = ∑ a, ∑ b, E_{ab} ⊗ₖ E_{ba}` is the quantum swap operator, `S` is infeasible for
   `partialTraceConstraintSet (-1)` (`tr_L(S (W ⊗ₖ I₂)) = W` for all `W`), whereas
   `R(S) = S` has eigenvalue `-1` (`S vec(E₀₁ - E₁₀) = -vec(E₀₁ - E₁₀)`) and minimizes both the
   unpermuted eigenvalue nearness problem and the rank-`(2² - 1)` nearness problem.
2. **Section 5.1 (Lemmas 5.1–5.2 and Theorem 5.3)**: on `Fin 1`, `f Y = ‖Y‖_F`,
   `A = !![2]`, `B = !![1]`, `C = !![1]`, `μ = 1`, and the nonconvex closed constraint set
   `S = {!![0], !![5 / 2]}`, (a) the global minimizer `X_opt = !![5 / 2]` violates the first-order
   variational inequality of Lemma 5.1, and (b) the constant Dykstra sequence
   `(X_k, Y_k, Δ_k) = (!![0], !![2], !![1])` satisfies Algorithm 2 (`IsDykstraSequence`) and
   converges to `(!![2], !![1])` with `Y_* = A - B X_* C`, yet `X_* = !![0]` is strictly
   suboptimal, contradicting Theorem 5.3.
3. **Lemma 5.6 & Algorithm 3**: on `Fin 1`, `M = !![0]`, `μ = 1`,
   `i = 1` satisfies `σ₁(M) ≥ (1 / 1)(σ₁(M) - 1 / μ)` (`0 ≥ -1`), so the unclipped formula yields
   `σ₁* = -1 < 0` and `Y_* = !![-1]` with objective `3 / 2 > 0`, whereas the true minimizer is
   `!![0]` with objective `0`.
-/

public section

namespace Papers.arxiv_2605_30181

open scoped Kronecker Matrix Matrix.Norms.Frobenius

/-! ### 1. Counterexample to Unpermuted Proposition 3.5 and Corollary 3.6 -/

section PartialTraceErratum

/-- **Counterexample to unpermuted Proposition 3.5 (`prop:partial-trace`) and Corollary 3.6
(`cor:partial-trace`) in `arXiv:2605.30181v1`**: with `p = Fin 2`, `A = S` (the swap operator),
`B₁ = B₂ = C₁ = C₂ = 1`, and `λ = -1`:
1. `S ∉ partialTraceConstraintSet (-1)` (since `tr_L(S (W ⊗ₖ I₂)) = W` for all `W`), so `S` is
   not a minimizer of `(3.11)`;
2. `R(S)` is a global minimizer of the unpermuted eigenvalue nearness problem `(3.12)` with
   objective `0`;
3. `R(S) - (-1) • 1` is a global minimizer of the unpermuted rank-`(2² - 1)` nearness problem
   `(3.14)` with objective `0`. -/
theorem erratum_partialTrace_prop_and_cor_counterexample :
    (let S : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      ∑ a : Fin 2, ∑ b : Fin 2, Matrix.single a b (1 : ℝ) ⊗ₖ Matrix.single b a (1 : ℝ)
    let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let I₄ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let R := Matrix.kroneckerRearrange ℝ (Fin 2) (Fin 2) (Fin 2) (Fin 2)
    ¬ IsNearnessMinimizer (fun M ↦ ‖M‖) S (I₂ ⊗ₖ I₂) (I₂ ⊗ₖ I₂)
        (partialTraceConstraintSet (-1)) S ∧
    IsNearnessMinimizer (fun M ↦ ‖M‖) (R S) (I₂ᵀ ⊗ₖ I₂) (I₂ ⊗ₖ I₂ᵀ)
        (eigenvalueConstraintSet (-1)) (R S) ∧
    IsNearnessMinimizer (fun M ↦ ‖M‖)
        (R S - (-1 : ℝ) • ((I₂ᵀ * I₂ᵀ) ⊗ₖ (I₂ * I₂)))
        (I₂ᵀ ⊗ₖ I₂) (I₂ ⊗ₖ I₂ᵀ)
        (rankConstraintSet (Fintype.card (Fin 2 × Fin 2) - 1))
        (R S - (-1 : ℝ) • I₄)) := by
  intro S I₂ I₄ R
  have hwit := Matrix.swapPartialTrace_witness_fin_two
  have hnot_mem : S ∉ partialTraceConstraintSet (-1) := by
    rintro ⟨W, hW, htr⟩
    have hW_eq : W = (-1 : ℝ) • W := (hwit.1 W).symm.trans htr
    apply hW
    ext i j
    have hij := congrFun (congrFun hW_eq i) j
    simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, one_mul] at hij
    simp only [Matrix.zero_apply]
    linarith
  have hRS_eq : R S = S := by
    ext ⟨j₂, i₂⟩ ⟨j₁, i₁⟩
    simp only [R, S, Matrix.kroneckerRearrange_apply, Matrix.sum_apply, Matrix.kronecker_apply,
      Matrix.single_apply]
    rw [Finset.sum_eq_single i₁ (fun a _ ha ↦ by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single j₁ (fun b _ hb ↦ by simp [hb]) (by simp)]
    rw [Finset.sum_eq_single j₂ (fun a _ ha ↦ by simp [ha]) (by simp)]
    rw [Finset.sum_eq_single i₂ (fun b _ hb ↦ by simp [hb]) (by simp)]
    fin_cases j₂ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases i₁ <;> simp
  have heig_mem : R S ∈ eigenvalueConstraintSet (-1) := by
    rcases hwit.2 with ⟨W, hW, hmul⟩
    refine ⟨W.vec, ?_, ?_⟩
    · intro hv
      apply hW
      apply (Matrix.vecLinearEquiv ℝ (Fin 2) (Fin 2)).injective
      rw [Matrix.coe_vecLinearEquiv, Matrix.vec_zero]
      exact hv
    · simpa only [R] using hmul
  have hid_left : (I₂ᵀ ⊗ₖ I₂) = I₄ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [I₂, I₄]
  have hid_right : (I₂ ⊗ₖ I₂ᵀ) = I₄ := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
      simp [I₂, I₄]
  have hid_prod : (I₂ᵀ ⊗ₖ I₂) * R S * (I₂ ⊗ₖ I₂ᵀ) = R S := by
    rw [hid_left, hid_right, Matrix.one_mul, Matrix.mul_one]
  refine ⟨fun h ↦ hnot_mem h.1, ?_, ?_⟩
  · refine ⟨heig_mem, fun Xhat _ ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rw [hid_prod, sub_self, norm_zero]
    exact norm_nonneg _
  · refine ⟨?_, fun Y _ ↦ ?_⟩
    · change (R S - (-1 : ℝ) • I₄).rank ≤ Fintype.card (Fin 2 × Fin 2) - 1
      have hinj : ¬ Function.Injective (R S - (-1 : ℝ) • I₄).mulVec := by
        rcases heig_mem with ⟨v, hv, heig⟩
        intro hinj
        apply hv
        apply hinj
        rw [Matrix.mulVec_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          heig, sub_self]
      have hlt : (R S - (-1 : ℝ) • I₄).rank < Fintype.card (Fin 2 × Fin 2) := by
        by_contra hge
        have hle := (R S - (-1 : ℝ) • I₄).rank_le_card_height
        have heq : (R S - (-1 : ℝ) • I₄).rank = Fintype.card (Fin 2 × Fin 2) := by omega
        exact hinj ((Matrix.rank_eq_card_iff_mulVec_injective _).mp heq)
      omega
    · dsimp only [Set.mem_ofPred_eq]
      have h2 : ((I₂ᵀ * I₂ᵀ) ⊗ₖ (I₂ * I₂)) = I₄ := by
        simpa [I₂] using hid_left
      rw [hid_left, hid_right, h2, Matrix.one_mul, Matrix.mul_one, sub_self, norm_zero]
      exact norm_nonneg _

end PartialTraceErratum

/-! ### 2. Counterexample to Nonconvex Convergence in Section 5.1 (`lem:opt`, `thm:conv`) -/

section NonconvexDykstraErratum

private lemma finOne_frobenius_norm (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖M‖ = |M 0 0| := by
  have hsq : ‖M‖ ^ 2 = |M 0 0| ^ 2 := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
    simp [Matrix.trace, Matrix.mul_apply, sq]
  exact (sq_eq_sq₀ (norm_nonneg M) (abs_nonneg (M 0 0))).mp hsq

/-- **Counterexample to nonconvex Lemma 5.1 (`lem:opt`) and Theorem 5.3 (`thm:conv`) in
`arXiv:2605.30181v1`**: on `Fin 1`, with `f Y = ‖Y‖_F`, `A = !![2]`, `B = !![1]`, `C = !![1]`,
`μ = 1`, and the nonconvex closed set `S = {!![0], !![5 / 2]}`:
1. `X_opt = !![5 / 2]` is the unique global minimizer of `min_{X ∈ S} f(A - B X C)` (with
   objective `1 / 2 < 2`), yet there is **no** subgradient `G_* ∈ matSubdiff f (A - B X_opt C)`
   satisfying `tr(G_*ᵀ B (X_opt - X) C) ≥ 0` for all `X ∈ S` (contradicting Lemma 5.1);
2. The constant sequence `(X_k, Y_k, Δ_k) = (!![0], !![2], !![1])` satisfies `IsDykstraSequence`
   (Algorithm 2) and converges to `(!![2], !![1])` with `Y_* = A - B X_* C`, yet
   `X_* = !![0]` is **not** a global minimizer on `S` (contradicting Theorem 5.3). -/
theorem erratum_nonconvex_dykstra_counterexample :
    (let f : Matrix (Fin 1) (Fin 1) ℝ → ℝ := fun Y ↦ ‖Y‖
    let A : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let B : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let C : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    let S : Set (Matrix (Fin 1) (Fin 1) ℝ) := {!![(0 : ℝ)], !![(5 / 2 : ℝ)]}
    let Xopt : Matrix (Fin 1) (Fin 1) ℝ := !![(5 / 2 : ℝ)]
    let Xstat : Matrix (Fin 1) (Fin 1) ℝ := !![(0 : ℝ)]
    let Ystat : Matrix (Fin 1) (Fin 1) ℝ := !![(2 : ℝ)]
    let Dstat : Matrix (Fin 1) (Fin 1) ℝ := !![(1 : ℝ)]
    IsNearnessMinimizer f A B C S Xopt ∧
    (¬ ∃ Gstar ∈ matSubdiff f (A - B * Xopt * C),
      ∀ X ∈ S, (Gstarᵀ * (B * (Xopt - X) * C)).trace ≥ 0) ∧
    IsDykstraSequence f A B C S 1 (fun _ ↦ Xstat) (fun _ ↦ Ystat) (fun _ ↦ Dstat) ∧
    Ystat = A - B * Xstat * C ∧
    ¬ IsNearnessMinimizer f A B C S Xstat) := by
  intro f A B C S Xopt Xstat Ystat Dstat
  have hval_opt : f (A - B * Xopt * C) = 1 / 2 := by
    simp only [f, finOne_frobenius_norm, A, B, C, Xopt, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    norm_num
  have hval_stat : f (A - B * Xstat * C) = 2 := by
    simp only [f, finOne_frobenius_norm, A, B, C, Xstat, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero]
    norm_num
  have hmin_opt : IsNearnessMinimizer f A B C S Xopt := by
    refine ⟨by simp [S, Xopt], fun X hX ↦ ?_⟩
    dsimp only [Set.mem_ofPred_eq]
    rcases hX with rfl | rfl
    · rw [hval_opt, hval_stat]
      norm_num
    · exact le_rfl
  have hnot_opt_cond : ¬ ∃ Gstar ∈ matSubdiff f (A - B * Xopt * C),
      ∀ X ∈ S, (Gstarᵀ * (B * (Xopt - X) * C)).trace ≥ 0 := by
    rintro ⟨Gstar, hG, hvar⟩
    rw [mem_matSubdiff_iff] at hG
    have hY0 := hG 0
    have hY2 := hG (2 • (A - B * Xopt * C))
    have htr0 : (Gstarᵀ * (0 - (A - B * Xopt * C))).trace = (1 / 2 : ℝ) * Gstar 0 0 := by
      simp [Matrix.trace, Matrix.mul_apply, A, B, C, Xopt]
      ring
    have htr2 :
        (Gstarᵀ * (2 • (A - B * Xopt * C) - (A - B * Xopt * C))).trace =
          -(1 / 2 : ℝ) * Gstar 0 0 := by
      simp [Matrix.trace, Matrix.mul_apply, A, B, C, Xopt]
      ring
    have hf0 : f 0 = 0 := by simp [f]
    have hf2 : f (2 • (A - B * Xopt * C)) = 1 := by
      simp only [f, finOne_frobenius_norm, A, B, C, Xopt, Matrix.smul_apply, Matrix.sub_apply,
        Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero]
      norm_num
    rw [hval_opt, hf0, htr0] at hY0
    rw [hval_opt, hf2, htr2] at hY2
    have hG_eq : Gstar 0 0 = -1 := by linarith
    have hX0 := hvar Xstat (by simp [S, Xstat])
    have htr_stat : (Gstarᵀ * (B * (Xopt - Xstat) * C)).trace = (5 / 2 : ℝ) * Gstar 0 0 := by
      simp [Matrix.trace, Matrix.mul_apply, B, C, Xopt, Xstat]
      ring
    rw [htr_stat, hG_eq] at hX0
    linarith
  have hdyk : IsDykstraSequence f A B C S 1 (fun _ ↦ Xstat) (fun _ ↦ Ystat) (fun _ ↦ Dstat) := by
    refine ⟨fun _ ↦ ⟨by simp [S, Xstat], fun X hX ↦ ?_⟩, fun _ Y' _ ↦ ?_, fun _ ↦ ?_⟩
    · dsimp only [Set.mem_ofPred_eq]
      rcases hX with rfl | rfl
      · exact le_rfl
      · simp only [finOne_frobenius_norm, Ystat, A, B, C, Xstat, Dstat, Matrix.add_apply,
          Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero]
        norm_num
    · dsimp only [Set.mem_ofPred_eq]
      simp only [f, finOne_frobenius_norm, Ystat, A, B, C, Xstat, Dstat, Matrix.add_apply,
        Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, sq_abs]
      have h52 : |(2 : ℝ)| + 1 / 2 * ((2 : ℝ) - 2 + 1 * 0 * 1 - 1) ^ 2 = 5 / 2 := by norm_num
      rw [h52]
      rcases le_total 0 (Y' 0 0) with hy | hy
      · rw [abs_of_nonneg hy]
        nlinarith [sq_nonneg (Y' 0 0 - 2)]
      · rw [abs_of_nonpos hy]
        nlinarith [sq_nonneg (Y' 0 0 - 4)]
    · ext i j
      fin_cases i
      fin_cases j
      simp [Ystat, A, B, C, Xstat, Dstat]
  have hYstat_eq : Ystat = A - B * Xstat * C := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Ystat, A, B, C, Xstat]
  have hnot_stat : ¬ IsNearnessMinimizer f A B C S Xstat := by
    intro h
    have hle := h.2 (show Xopt ∈ S by simp [S, Xopt])
    dsimp only [Set.mem_ofPred_eq] at hle
    rw [hval_stat, hval_opt] at hle
    norm_num at hle
  exact ⟨hmin_opt, hnot_opt_cond, hdyk, hYstat_eq, hnot_stat⟩

end NonconvexDykstraErratum

/-! ### 3. Counterexample to Unclipped Spectral-Norm Proximal Formula (`lem:spec`) -/

section SpectralProximalErratum

/-- **Counterexample to unclipped Lemma 5.6 (`lem:spec`) in `arXiv:2605.30181v1`**: for
`M = !![0] : Matrix (Fin 1) (Fin 1) ℝ` and `μ = 1`, `i = 1` satisfies
`σ₁(M) ≥ (1 / 1) * (σ₁(M) - 1 / μ)` (`0 ≥ -1`), so the unclipped formula produces
`σ₁* = -1 < 0` and `Y_* = !![-1]` with objective value `3 / 2 > 0`, whereas `!![0]` achieves `0`.
-/
theorem erratum_spectral_proximal_unclipped_counterexample :
    (let M : Matrix (Fin 1) (Fin 1) ℝ := 0
    let μ : ℝ := 1
    let σ₁ : ℝ := 0
    let σ₁_star : ℝ := (1 : ℝ)⁻¹ * (σ₁ - μ⁻¹)
    let Y_unclipped : Matrix (Fin 1) (Fin 1) ℝ := !![σ₁_star]
    σ₁ ≥ (1 : ℝ)⁻¹ * (σ₁ - μ⁻¹) ∧
    σ₁_star < 0 ∧
    Matrix.spectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) +
      (μ / 2) * ‖(0 : Matrix (Fin 1) (Fin 1) ℝ) - M‖ ^ 2 <
    Matrix.spectralNorm Y_unclipped + (μ / 2) * ‖Y_unclipped - M‖ ^ 2) := by
  intro M μ σ₁ σ₁_star Y_unclipped
  have hcond : σ₁ ≥ (1 : ℝ)⁻¹ * (σ₁ - μ⁻¹) := by norm_num [σ₁, μ]
  have hneg : σ₁_star < 0 := by norm_num [σ₁_star, σ₁, μ]
  have hspec0 : Matrix.spectralNorm (0 : Matrix (Fin 1) (Fin 1) ℝ) = 0 :=
    Matrix.spectralNorm_zero
  have hspec_nonneg : 0 ≤ Matrix.spectralNorm Y_unclipped :=
    Matrix.spectralNorm_nonneg Y_unclipped
  have hfnorm : ‖Y_unclipped - M‖ ^ 2 = 1 := by
    rw [sub_zero, finOne_frobenius_norm]
    simp [Y_unclipped, σ₁_star, σ₁, μ]
  refine ⟨hcond, hneg, ?_⟩
  rw [hspec0, sub_self, norm_zero, hfnorm]
  linarith

end SpectralProximalErratum

end Papers.arxiv_2605_30181
