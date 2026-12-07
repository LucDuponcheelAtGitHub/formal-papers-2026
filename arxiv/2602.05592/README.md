# Formalization of *An invariant modification of the bilinear form test*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Ángelo Gárate, Felipe Osorio, and Federico Crudu, *An invariant modification of the bilinear form test* (`arXiv:2602.05592v1`, 2026-02-05).

## Scope

Every mathematical definition, theorem, example, and counterexample in the compiled LaTeX source (`BF_invariance.tex`) is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4.2 (the empirical Monte Carlo simulation table) and Section 5 concluding prose carry no additional formal theorem statements; the mathematical model and reparameterization analysis of Section 4.1 (Goh–King) and the non-invariance example of Section 5 (Gregory–Veall) are formalized in full. One repairable evaluation-point discrepancy in Theorem 3.1 / Definition 3.2 and the domain clarifications for Sections 4.1 and 5 are documented in [Formalization Notes](#formalization-notes).

## Module Structure

- `Papers/arxiv_2602_05592/Defs.lean`: Section 2 and Definition 3.2 objects — Fréchet-derivative Jacobian (`jacobian`), gradient (`grad`), Hessian (`hessian`), and chain rules (`jacobian_comp`, `grad_comp`); full-row-rank Moore–Penrose formula `G⁺ = Gᵀ (G Gᵀ)⁻¹` (`pinv_eq_transpose_mul_inv`); auxiliary matrices `bfMatrixS` and `bfMatrixOmega`; bilinear form test statistics `bfStat` (Equation (2.2)), `bfStatFun`, `feasibleBfStat` (Remark 2.1), `bfStatQuasiScore`, and `correctedBfStat` (Definition 3.2, Equation (3.3)); and unrestricted/constrained extremum estimator definitions and equivariance.
- `Papers/arxiv_2602_05592/Invariance.lean`: Section 3 main results — null-hypothesis equivalence under Equation (3.1) (`nullHypothesis_iff_of_reparam`), local-diffeomorphism invertibility of `K` (`isUnit_jacobian_of_local_diffeo`), invariance of `S` and `Ω` (`bfMatrixS_invariant`, `bfMatrixOmega_invariant`), Theorem 3.1 (`bfStat_invariant_thm1`, `bfStatFun_invariant_of_jacobian_eq`, `feasibleBfStat_invariant_thm1`), Definition 3.2 invariance (`correctedBfStat_invariant`, `correctedBfStat_feasible_invariant`), Greville's condition in Equation (3.2) (`greville_cond_iff_B2`, `greville_cond_fullRowRank_iff_B2`, `isSymm_transpose_mul_self_mul_mul_pinv`, `bfStat_invariant_of_greville`), and the quasi-score simplification `B = -A` (`bfStat_eq_quasiScore_of_eq_neg`, `bfStatQuasiScore_invariant`, `bfStat_invariant_quasiScore`).
- `Papers/arxiv_2602_05592/Examples.lean`: Section 4.1 Goh–King (1996) power reparameterization (`gohKing_jacobian_phiInv`, `gohKing_pinv_gStar`, `gohKing_B1`, `gohKing_B2`, `gohKing_B6`, `gohKing_null_iff`, `gohKing_null_iff_of_odd`, `gohKing_even_neg_one_mem_null`) and joint non-vacuity OLS regression witness (`gohKing_ols_invariance_witness`); Section 5 Gregory–Veall (1985) counterexample to Assumption B2 (`gregoryVeall_B6`, `gregoryVeall_B1`, `gregoryVeall_K_isUnit`, `gregoryVeall_not_B2`, `gregoryVeall_bfStat_not_invariant`).
- `Papers/arxiv_2602_05592/ErrataCounterexamples.lean`: Counterexample to the infeasible formulation of Theorem 3.1 when the Jacobian evaluation point `θ` differs from the constrained estimator `θTilde` (`thm1_counterexample_distinct_eval_points`).

### Shared Library Additions

- `PaperLib.LinearAlgebra.Matrix.ReverseOrderPinv`: Greville's (1966) Theorem 2 reverse-order law `(A * B).pinv = B.pinv * A.pinv` over star-ordered fields (`Matrix.pinv_mul_eq_pinv_mul_pinv_iff`), its Hermitian and algebraic formulations, invertible-factor specializations (`Matrix.pinv_mul_eq_pinv_mul_pinv_iff_of_isUnit_transpose`), and a concrete separation witness.

## Source & Attribution

- **Title**: *An invariant modification of the bilinear form test*
- **Author(s)**: Angelo Garate, Felipe Osorio, Federico Crudu
- **Copyright**: Copyright © 2026 Angelo Garate, Felipe Osorio, Federico Crudu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05592 (`arXiv:2602.05592v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### 1. Theorem 3.1 & Definition 3.2 (`BF_invariance.tex:237-289, 318-327`, `arXiv:2602.05592v1`)

#### Discrepancy

In Equation (2.2) (`BF_invariance.tex:192-197`), the bilinear form test statistic is defined as

$$BF_n(\mathbf{g}) = n \left\{\frac{\partial Q_n(\widetilde{\bm{\theta}}_n)}{\partial \bm{\theta}}\right\}^\top \mathbf{G}^+ \mathbf{S} \mathbf{\Omega}^{-1} \mathbf{g}(\widehat{\bm{\theta}}_n),$$

where the gradient $\partial Q_n / \partial \bm{\theta}$ is evaluated at the constrained estimator $\widetilde{\bm{\theta}}_n$, whereas $\mathbf{G} = \mathbf{G}(\bm{\theta})$ (and hence $\mathbf{S}$ and $\mathbf{\Omega}$) is evaluated at $\bm{\theta}$. In the proof of Theorem 3.1 (`BF_invariance.tex:281-286`), applying Assumption B3 at the constrained estimator $\widetilde{\bm{\theta}}_n$ yields the factor $\mathbf{K}(\bm{\phi}(\widetilde{\bm{\theta}}_n))^\top$, whereas Assumptions B1 and B2 evaluated at $\bm{\theta}$ yield $\mathbf{K}(\bm{\phi}(\bm{\theta}))^+ \mathbf{G}(\bm{\theta})^+$. Cancelling $\mathbf{K}\mathbf{K}^+ = \mathbf{I}$ therefore requires $\mathbf{K}(\bm{\phi}(\widetilde{\bm{\theta}}_n)) = \mathbf{K}(\bm{\phi}(\bm{\theta}))$, which holds automatically for the feasible statistic evaluated at $\bm{\theta} = \widetilde{\bm{\theta}}_n$ (Remark 2.1, `BF_invariance.tex:211-216`) or when $\mathbf{K}$ does not vary between $\widetilde{\bm{\theta}}_n$ and $\bm{\theta}$ (as on $H_0$ in Section 4.1), but need not hold for general nonlinear reparameterizations when $\bm{\theta} \neq \widetilde{\bm{\theta}}_n$. Definition 3.2 (`BF_invariance.tex:318-327`) defines $BF_n^c$ under the conditions of Theorem 3.1 and shares the same evaluation-point requirement.

#### Formal Counterexample

Proved under standard Lean axioms in `Papers.arxiv_2602_05592.thm1_counterexample_distinct_eval_points` (`Papers/arxiv_2602_05592/ErrataCounterexamples.lean`):

On $\Theta = \Theta_* = (0, \infty)^2$ with the smooth bijection $\bm{\phi}^{-1}(u_1, u_2) = (u_1^3, u_2^3)$, hypothesis map $g(\theta_1, \theta_2) = \theta_1 - \theta_2$, objective $Q(\theta_1, \theta_2) = -(\theta_1 - 9)^2 - (\theta_2 - 7)^2$, nonsingular matrices $\mathbf{A} = -2\mathbf{I}_2$ and $\mathbf{B} = 2\mathbf{I}_2 = -\mathbf{A}$, true parameter $\bm{\theta} = (1, 1) \in H_0$, constrained maximizer $\widetilde{\bm{\theta}} = (8, 8) \in H_0$, and unrestricted maximizer $\widehat{\bm{\theta}} = (9, 7)$, every standing and local assumption of Sections 2–3 (full row rank of $\mathbf{G}$, nonsingularity of $\mathbf{A}$ and $\mathbf{K}$, extremum optimality of $\widehat{\bm{\theta}}$ and $\widetilde{\bm{\theta}}$, and Assumptions B1–B6) holds simultaneously, yet $\mathbf{K}(\bm{\phi}(\widetilde{\bm{\theta}})) = 12\mathbf{I}_2 \neq 3\mathbf{I}_2 = \mathbf{K}(\bm{\phi}(\bm{\theta}))$ and

$$BF_1(\mathbf{g}_*) = 16 \neq 4 = BF_1(\mathbf{g}).$$

#### Repair

Evaluating $\mathbf{G}$, $\mathbf{S}$, and $\mathbf{\Omega}$ at $\widetilde{\bm{\theta}}_n$ (`Papers.arxiv_2602_05592.feasibleBfStat_invariant_thm1` and `Papers.arxiv_2602_05592.correctedBfStat_feasible_invariant`), or assuming $\mathbf{K}(\bm{\phi}(\widetilde{\bm{\theta}}_n)) = \mathbf{K}(\bm{\phi}(\bm{\theta}))$ (`Papers.arxiv_2602_05592.bfStatFun_invariant_of_jacobian_eq` and `Papers.arxiv_2602_05592.correctedBfStat_invariant`), restores the exact invariance conclusion $BF_n(\mathbf{g}_*) = BF_n(\mathbf{g})$ and $BF_n^c = BF_n(\mathbf{g})$. The matrix-level statement using a single common Jacobian $\mathbf{K}$ holds verbatim (`Papers.arxiv_2602_05592.bfStat_invariant_thm1`).

### 2. Parameter-Space Domain Clarifications (Sections 4.1 and 5, `BF_invariance.tex:363-409, 432-443`)

- **Section 4.1 (Goh–King, `BF_invariance.tex:363-409`)**: For even exponents $k$ (such as $k \in \{-2, 2\}$ in Table 1), the map $\beta_* \mapsto \beta_*^k$ fails to be injective on $\mathbb{R} \setminus \{0\}$ and $\beta_*^k - 1 = 0$ admits $\beta_* = -1 \neq 1$ (`Papers.arxiv_2602_05592.gohKing_even_neg_one_mem_null`). Restricting the parameter spaces to $\Theta = \Theta_* = \{(\gamma, \beta) \in \mathbb{R}^2 : \beta > 0\}$ makes $\bm{\phi}^{-1}(\gamma_*, \beta_*) = (\gamma_*, \beta_*^k)$ a global diffeomorphism with inverse $\bm{\phi}(\gamma, \beta) = (\gamma, \beta^{1/k})$ for every nonzero $k \in \mathbb{Z}$ (`gohKing_leftInv`, `gohKing_rightInv`, `gohKing_null_iff`, and `gohKing_ols_invariance_witness`). For odd $k \neq 0$, the null-hypothesis equivalence $g_*(\gamma_*, \beta_*) = 0 \iff \beta_* = 1$ holds without positivity (`gohKing_null_iff_of_odd`).
- **Section 5 (Gregory–Veall, `BF_invariance.tex:432-443`)**: Since $g(\theta_1, \theta_2) = \theta_1 - 1/\theta_2$ and $\bm{\phi}^{-1}(\theta_{*1}, \theta_{*2}) = ((\theta_{*1} + 1)\theta_{*2} - 1, 1/\theta_{*2})$ divide by the second coordinate, the natural parameter domain is $\{\theta_2 \neq 0\}$ (`gregoryVeall_phiInv_involutive`, `gregoryVeall_B6`, `gregoryVeall_B1`, `gregoryVeall_K_isUnit`).
