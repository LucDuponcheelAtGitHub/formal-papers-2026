# Implicit Bias and Convergence of Matrix Stochastic Mirror Descent (`arXiv:2602.18997v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Danil Akhtiamov, Reza Ghane, Omead Pooladzandi, and Babak Hassibi,
*Implicit Bias and Convergence of Matrix Stochastic Mirror Descent* (`arXiv:2602.18997v2`).

## Source & Attribution

- **Title**: *Implicit Bias and Convergence of Matrix Stochastic Mirror Descent*
- **Author(s)**: Danil Akhtiamov, Reza Ghane, Omead Pooladzandi, Babak Hassibi
- **Copyright**: Copyright © 2026 Danil Akhtiamov, Reza Ghane, Omead Pooladzandi, Babak Hassibi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.18997 (`arXiv:2602.18997v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, standing assumptions, examples, remarks, lemmas, and theorems in
Sections II–V-A of `matrix_mirror_descent.tex` (`arXiv:2602.18997v2`)
are formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Proof-step discrepancy & repair**:
  An intermediate step in the proof of Lemma 5 (`matrix_mirror_descent.tex:408`) relies on
  `P + W_{t-1} ∈ ℬ`, which can fail under Assumptions 1–6 (`Errata.lean`); `ConvergenceRate.lean`
  proves Lemma 5 and Theorem 1 Part 2 directly via a dual-segment pullback argument without that
  assumption. See [Formalization Notes](#formalization-notes) for details.
- **Empirical experiments**:
  Section V-B (Results) and Figure 1 (`completion_error_vs_sampling.png`) report synthetic
  numerical experiments comparing SVT, Soft-Impute, and Schatten-`p` SMD; the algorithmic operators
  from Section V-A (Methods) (`singularValueSoftThreshold`, `entryProjection`, `svtStep`, `softImputeStep`,
  `schattenRegularizedPotential`) are formalized, while empirical simulation plots are not theorems.

## Module Map

- [`../arxiv_2602_18997.lean`](Papers/arxiv_2602_18997/) — Umbrella module exporting all seven files.
- [`Defs.lean`](Papers/arxiv_2602_18997/Defs.lean) — `LinearConstraintSystem`, `trainingObjective`, `batchLoss`,
  `IsMatrixSMDStep`, `IsMatrixSMDTrajectory`, Frobenius convexity and Bregman trace bridges,
  `schattenNorm_rpow_eq_sum_min`, `LossAssumptions`, `Assumptions1To4`, `Assumptions1To5`,
  `Assumptions1To6`, `IsKKTPoint`, `bregmanSublevel`, `bregmanRatioConstant`,
  `singularValueSoftThreshold`, `entryProjection`, `svtStep`, and `softImputeStep`.
- [`Identities.lean`](Papers/arxiv_2602_18997/Identities.lean) — Lemma 1 (`bregmanDivergence_three_point_trace`), Lemma 2
  (`smd_bregman_identity_general`, `smd_bregman_identity`), loss quadratic lower bounds,
  telescoping descent, gradient continuity, and sublevel compactness (`isCompact_bregmanSublevel`).
- [`ImplicitBias.lean`](Papers/arxiv_2602_18997/ImplicitBias.lean) — KKT characterization
  (`isKKTPoint_iff_isMinOn_bregmanDivergence`), existence/uniqueness of `W_*`
  (`existsUnique_bregmanProjection`), dual-span invariance (`smd_gradient_sub_mem_span_row`), and
  asymptotic implicit bias convergence (`tendsto_smd_of_tendsto_trainingObjective`,
  `tendsto_smd_of_periodic_batch_coverage`, `ae_tendsto_smd_of_condExp_unbiased`).
- [`ConvergenceRate.lean`](Papers/arxiv_2602_18997/ConvergenceRate.lean) — Remark 1 (`bregmanRatioConstant_bddAbove`,
  `bregmanRatioConstant_le_half_C`), Lemma 3 (`smd_bregman_descent_bregman_loss`), Lemma 4
  (`projRowSpan`, `orthogonal_decomp_feasible`), Lemma 5 (`deterministic_bregman_contraction_bound`,
  `expected_bregman_contraction_step_pmf`, `expected_bregman_contraction_step`), and Theorem 1
  Part 2 (`matrix_smd_exponential_convergence_pmf`, `matrix_smd_exponential_convergence`).
- [`Examples.lean`](Papers/arxiv_2602_18997/Examples.lean) — Matrix completion (`matrixCompletionSystem`,
  `matrixCompletionSystem_sigma_p_pos`), multi-class classification
  (`multiclassClassificationSystem`, `multiclassClassificationSystem_rowMatrix_eq_kronecker`,
  `multiclassClassificationSystem_sigma_p_pos_iff`), and joint non-vacuity witness
  (`exists_joint_assumptions1To6_witness`).
- [`SchattenPotential.lean`](Papers/arxiv_2602_18997/SchattenPotential.lean) — Schatten-`p` regularized mirror potentials
  (`schattenRegularizedPotential`) for `p ≥ 2` (`schattenRegularizedPotential_assumptions1To6_of_two_le`)
  and `1 < p < 2` (`schattenRegularizedPotential_assumptions1To5_of_lt_two`,
  `schattenRegularizedPotential_assumptions1To6_iff_of_lt_two`).
- [`Errata.lean`](Papers/arxiv_2602_18997/Errata.lean) — Compiling counterexample
  (`exists_assumptions1To6_bregman_proj_step_counterexample`) to the intermediate step at
  `matrix_mirror_descent.tex:408`.
- [Formalization Notes](#formalization-notes) — Statement and proof-step notes for `arXiv:2602.18997v2`.

## Formalization Notes

### Proof-Step Notes and Errata for `arXiv:2602.18997v2`

This document records statement and proof-step discrepancies found while formalizing
`arXiv:2602.18997v2` (*Implicit Bias and Convergence of Matrix Stochastic Mirror Descent*,
`matrix_mirror_descent.tex`).

### 1. Intermediate projection bound in Lemma 5 (`matrix_mirror_descent.tex:408`)

- **Compiled location**: Section IV-C (`Proofs` → `Convergence Rate`), proof of Lemma 5,
  `matrix_mirror_descent.tex:406–411`.
- **Discrepancy under standing assumptions**: After decomposing `W_* - W_{t-1} = P + P^⊥` with
  `vec(P) ∈ range(Aᵀ)` and `A vec(P^⊥) = 0` (Lemma 4), the paper bounds `‖P‖_F^2` below via

  ```text
  ‖P‖_F^2 = ‖P + W_{t-1} - W_{t-1}‖_F^2 ≥ (1 / L) D_ψ(P + W_{t-1}, W_{t-1}) ≥ (1 / L) D_ψ(W_*, W_{t-1}),
  ```

  where `L := max_{U, V ∈ ℬ} D_ψ(U, V) / ‖U - V‖_F^2` and
  `ℬ = {W : D_ψ(W_*, W) ≤ D_ψ(W_*, W₀)}`. While `W_{t-1} ∈ ℬ` holds along Matrix SMD trajectories,
  the point `P + W_{t-1}` need not belong to `ℬ` (even at `t = 1` where `W_{t-1} = W₀`). Because `L`
  is defined as a supremum only over `ℬ × ℬ` (and Assumption 6 restricts `C²` regularity and the
  Hessian bound `‖∇²ψ(W)‖_{op} ≤ C` to `ℬ`), `D_ψ(P + W_{t-1}, W_{t-1})` can strictly exceed
  `L ‖P‖_F^2`.
- **Formal counterexample**: `Papers.arxiv_2602_18997.exists_assumptions1To6_bregman_proj_step_counterexample`
  in [`Papers/arxiv_2602_18997/Errata.lean`](Papers/arxiv_2602_18997/Errata.lean) exhibits an overparameterized `2 × 1`
  matrix completion problem (`p = 1 < 2`, `B = 1`, `A = [1 0]`, `b = [0]`, `W₀ = (1, 0)ᵀ`,
  `W_* = (0, 9)ᵀ`) with
  `ψ(x, y) = (1 / 2)(100 x^2 + 18 x y + y^2) + 100 max(1 - (9x + y), 0)^3`, quadratic loss
  `ℓ₀(r) = (1 / 2) r^2`, `ν = 1 / 10`, `μ = 1`, `η = 1`, and `C = 101`. Every `W ∈ ℬ` satisfies
  `9x + y > 4 > 1`, so `ψ` is quadratic on a neighborhood of `ℬ`, all of `Assumptions1To6` and
  `‖∇²ψ(W)‖_{op} ≤ C` hold on `ℬ`, `0 < L ≤ 101 / 2`, and the explicit Matrix SMD trajectory at
  `t = 1` (`W_seq 0 = W₀`) has `P = (-1, 0)ᵀ`, `‖P‖_F^2 = 1`, `P + W₀ = (0, 0)ᵀ ∉ ℬ`, and
  `D_ψ(P + W₀, W₀) = 150 > (101 / 2) * 1 ≥ L ‖P‖_F^2`.
- **Sharp repair (Lemma 5 and Theorem 1 Part 2 remain true as stated)**: In
  [`Papers/arxiv_2602_18997/ConvergenceRate.lean`](Papers/arxiv_2602_18997/ConvergenceRate.lean) (`breg_ratio_proj` and
  `deterministic_bregman_contraction_bound`), the required inequality
  `D_ψ(W_*, W_{t-1}) ≤ L ‖P‖_F^2` is proved directly without passing through `P + W_{t-1}`:
  by the dual-span invariant `∇ψ(W_*) - ∇ψ(W_{t-1}) ∈ span{a₁, …, a_p}`, pulling back the dual
  line segment `s ↦ (1 - s) ∇ψ(W_{t-1}) + s ∇ψ(W_*)` produces a path inside `ℬ` giving
  `‖∇ψ(W_*) - ∇ψ(W_{t-1})‖_F^2 / (4 L) ≤ D_ψ(W_{t-1}, W_*)`, which combined with the symmetric
  Bregman identity `D_ψ(W_*, W_{t-1}) + D_ψ(W_{t-1}, W_*) = ⟪∇ψ(W_*) - ∇ψ(W_{t-1}), P⟫_ℝ` yields
  `D_ψ(W_*, W_{t-1}) ≤ L ‖P‖_F^2`. Thus Lemma 5 and Theorem 1 Part 2 (Eq. (5)) hold
  unconditionally under Assumptions 1–6 as stated.
