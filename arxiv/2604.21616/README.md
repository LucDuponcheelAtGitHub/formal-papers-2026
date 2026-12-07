# Convergence Rate Analysis of SOAP with Arbitrary Orthogonal Projection Matrices

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Huan Li and Zhouchen Lin**, *"Convergence Rate Analysis of SOAP with Arbitrary Orthogonal Projection Matrices"* (`arXiv:2604.21616v3`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing
Huan Li and Zhouchen Lin, *"Convergence Rate Analysis of SOAP with Arbitrary Orthogonal Projection Matrices"* (`arXiv:2604.21616v3`, staged LaTeX source `SOAP.tex`).

### 1. Omitted Hyperparameter Condition `0 ≤ θ < 1` in Standalone Lemma 1

- **Source location**: `SOAP.tex` (`arXiv:2604.21616v3`), Lemma 1 (Eq. (12), lines 384–392) and its proof (lines 407–408).
- **Note**: Lemma 1 states that under Assumptions 1–3, Algorithm 2 satisfies
  \[
    \mathbb{E}_k\!\left[\|\nabla f(X_k) - M_k\|_F^2 \mid \mathcal{F}_{k-1}\right]
    \le \theta \|M_{k-1} - \nabla f(X_{k-1})\|_F^2
      + \frac{L^2 \eta^2}{(1 - \theta)\sqrt{\varepsilon}}
        \left\|\frac{P_{k-2}^T M_{k-1} Q_{k-2}}{\sqrt[4]{V_{k-1} + \varepsilon}}\right\|_F^2
      + (1 - \theta)^2 \sigma_F^2
  \]
  without repeating the momentum decay restriction $0 \le \theta < 1$. In Theorem 1 (`SOAP.tex`, line 234), the parameter choice $1 - \theta = \sqrt{\frac{L(f(X_1) - f^*)}{K \hat{\sigma}_F^2}}$ with $\gamma \in (0, 1]$ ensures $0 \le \theta < 1$, so Theorem 1 itself is unaffected. However, as a standalone statement, Lemma 1's proof (lines 407–408) applies Young's inequality with weight $\frac{1 - \theta}{\theta} > 0$ and bounds $\frac{\theta}{1 - \theta} \le \frac{1}{1 - \theta}$, both of which require $0 \le \theta < 1$. When $\theta > 1$, the factor $\frac{L^2 \eta^2}{(1 - \theta)\sqrt{\varepsilon}}$ becomes negative and $\theta^2$ exceeds $\theta$, causing the inequality to fail.
- **Lean counterexample**: `Papers.arxiv_2604_21616.lemma1_theta_range_counterexample` (`Papers/arxiv_2604_21616/StochasticExamples.lean`) constructs a two-step stochastic optimization instance on $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with uniform probability measure, strictly increasing filtration $\mathcal{F}_0 < \mathcal{F}_1 < \mathcal{F}_2$, quadratic objective $f(X) = \frac{1}{2}\|X\|_F^2$ ($L = 1$, $f^* = 0$), $\eta = 1$, $\beta = \frac{1}{2}$, $\varepsilon = 1$, $\sigma_F = \sigma_{op} = 1$, and $\theta = 2$, satisfying Assumptions 1, 2, and 3 across every step $1 \le s \le 2$, for which Eq. (12) fails at $k = 2$.
- **Amended Lean statement**: `Papers.arxiv_2604_21616.gsoap_momentum_error_condExp_le` (`Papers/arxiv_2604_21616/MomentumError.lean`) includes the hypotheses `0 ≤ cfg.theta` and `cfg.theta < 1` (along with the index bound `2 ≤ k` required for $P_{k-2}, Q_{k-2}$ and standard algorithm range conditions `0 ≤ cfg.beta ≤ 1`, `0 < cfg.eps`).

## Source & Attribution

- **Title**: *Convergence Rate Analysis of SOAP with Arbitrary Orthogonal Projection Matrices*
- **Author(s)**: Huan Li, Zhouchen Lin
- **Copyright**: Copyright © 2026 Huan Li, Zhouchen Lin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.21616v3 (`arXiv:2604.21616v3`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, intermediate lemmas, algorithms, and main convergence rate bounds of `arXiv:2604.21616v3` (`SOAP.tex`) are formalized inside `namespace Papers.arxiv_2604_21616` under standard Lean axioms, with zero custom axioms or external megatheorems:

1. **Canonical Shared Carriers**:
   - Orthogonal projection matrices `P_k ∈ Matrix.orthogonalGroup (Fin m) ℝ` and `Q_k ∈ Matrix.orthogonalGroup (Fin n) ℝ`.
   - Frobenius norm and inner product (`TauCeti.Analysis.Matrix.Frobenius`), spectral operator norm (`Matrix.instL2OpNormedAddCommGroup` and `PaperLib.Analysis.Matrix.OperatorNormFrobenius`), nuclear norm (`Matrix.nuclearNorm`), full singular value decomposition (`Matrix.FullSVD`), and entrywise $\ell_1$ norm (`Matrix.entryL1Norm`).
   - Coordinate-free Frobenius $L$-smoothness via `TauCeti.HasLipschitzGrad` (`PaperLib.Analysis.Optimization.Smoothness`).
   - Measure-theoretic filtrations (`MeasureTheory.Filtration`), Bochner conditional expectations (`MeasureTheory.condExp`), and conditional Jensen inequalities on arbitrary probability spaces `[IsProbabilityMeasure μ]`.
2. **Generalized SOAP (Algorithm 2) & Original SOAP (Algorithm 1)**:
   - Theorem 1 (`gsoap_convergence_rate`) establishes both the projected entrywise $\ell_1$ gradient bound (Eq. (3)) and the primal nuclear-norm gradient bound (Eq. (4); summarized asymptotically in Eq. (1)):
     \[
       \frac{1}{K}\sum_{k=1}^K \mathbb{E}\!\left[\|P_{k-1}^T \nabla f(X_k) Q_{k-1}\|_1\right],\;
       \frac{1}{K}\sum_{k=1}^K \mathbb{E}\!\left[\|\nabla f(X_k)\|_*\right]
       \le 10\sqrt{\frac{\hat{\sigma}_F^2 L (f(X_1) - f^*)}{K \sigma_{op}^2}}
         + 4\sqrt{mn}\sqrt[4]{\frac{\hat{\sigma}_F^2 L (f(X_1) - f^*)}{K}}.
     \]
   - Original SOAP (Algorithm 1) is formalized with its Kronecker preconditioners $L_k, R_k$, periodic eigenbasis updates every $T$ steps, exact trajectory reduction to Generalized SOAP (`soapX_eq_gsoapX`, `soapM_eq_gsoapM`, `soapV_eq_gsoapV`, `soapG_eq_gsoapG`), convergence for general measurable eigenvector selectors (`soap_convergence_rate`), and convergence on arbitrary countable sample spaces `[Countable Ω]` and arbitrary filtrations `ℱ` using Mathlib's canonical `Matrix.IsHermitian.eigenvectorUnitary` (`soap_convergence_rate_of_countable`), without requiring Borel-measurable eigenvector selection across repeated eigenvalues.
   - Integrability of the trajectory iterates and norms is derived automatically by induction from smoothness of $f$, adaptedness of $(P_k, Q_k, \mathrm{gradOracle}_k)$, and square-integrability of the stochastic gradient noise (`gsoap_integrable` and `soap_integrable_of_countable`).

See `## Formalization Notes` for a note on the omitted $0 \le \theta < 1$ hyperparameter range in standalone Lemma 1 (Eq. (12)) and its stochastic counterexample.

## Module Structure & Source Correspondence

| Module | Source Correspondence (`SOAP.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2604_21616/Defs.lean` | Section 1.1 (Assumptions 1–3, Eq. (2)), Algorithm 1 (SOAP), Algorithm 2 (Generalized SOAP), Eq. (7) | `entryDiv`, `entrySq`, `entrySqrt`, `entryFourthRoot`, `IsFrobeniusSmooth`, `GSOAP`, `gsoapX`, `gsoapM`, `gsoapV`, `gsoapTildeV`, `SOAP`, `soapX`, `soapL`, `soapR`, `soapP`, `soapQ` |
| `Papers/arxiv_2604_21616/MatrixNorms.lean` | Section 1.1, Eq. (5), Lemma 3, Section 2 SVD tightness remark (line 232) | `abs_orthogonal_mul_apply_sq_le_opNorm_sq`, `nuclearNorm_le_entryL1Norm`, `nuclearNorm_le_entryL1Norm_orthogonal_conj`, `entryL1Norm_orthogonal_conj_eq_nuclearNorm_of_isFullSVD`, `exists_orthogonal_entryL1Norm_eq_nuclearNorm`, `gsoap_one_step_descent`, `condExp_sqrt_le`, `inv_sqrt_le_condExp` |
| `Papers/arxiv_2604_21616/TrajectoryProperties.lean` | Section 1.1, Algorithm 2 adaptedness & $L^2$/$L^1$ integrability | `gsoapV_nonneg`, `gsoapTildeV_nonneg`, `gsoap_stronglyMeasurable`, `gsoap_integrable` |
| `Papers/arxiv_2604_21616/SOAPReduction.lean` | Algorithms 1 & 2 (lines 163–213), reduction of SOAP to Generalized SOAP | `isHermitian_soapL`, `isHermitian_soapR`, `soapX_eq_gsoapX`, `soapEigenvectorUnitary`, `soapP_stronglyMeasurable`, `soapP_stronglyMeasurable_of_countable`, `soap_integrable_of_countable` |
| `Papers/arxiv_2604_21616/ConditionalBounds.lean` | Section 1 orthogonal pull-out, Eq. (8), Theorem 1 conditional expectation steps (Eqs. (6) and (9)) | `condExp_orthogonal_conj_eq`, `condExp_gsoapGProj_apply_sq_le`, `condExp_gsoapV_apply_le_tildeV`, `condExp_neg_frobeniusNorm_sq_div_fourthRoot_gsoapV_le` |
| `Papers/arxiv_2604_21616/SecondMoment.lean` | Lemma 2 (lines 418–483) | `gsoap_second_moment_one_step`, `gsoap_second_moment_entry_le`, `gsoap_second_moment_integral_sum_le`, `gsoap_second_moment_sum_le` |
| `Papers/arxiv_2604_21616/MomentumError.lean` | Lemma 1 (Eq. (12), lines 384–415) & $k=1$ bound (lines 328–341) | `gsoap_momentum_error_condExp_le`, `gsoap_first_step_momentum_error_le` |
| `Papers/arxiv_2604_21616/LyapunovDescent.lean` | Theorem 1 Lyapunov descent & telescoping (Eqs. (6), (9)–(11), lines 265–274, 304–357) | `gsoapLyapunov`, `gsoap_first_step_expected_descent`, `gsoap_lyapunov_step_le`, `gsoap_sum_gradProj_weighted_le` |
| `Papers/arxiv_2604_21616/Convergence.lean` | Theorem 1 (Eqs. (3)–(4), lines 233–246, 357–381) | `gsoap_convergence_rate`, `soap_convergence_rate`, `soap_convergence_rate_of_countable` |
| `Papers/arxiv_2604_21616/StochasticExamples.lean` | Stochastic non-vacuity witnesses & Lemma 1 sharpness counterexample | `gsoap_convergence_rate_nonvacuous_witness`, `soap_convergence_rate_nonvacuous_witness`, `lemma1_theta_range_counterexample` |
| `Papers/arxiv_2604_21616.lean` | Top-level re-export umbrella | Exports `Papers.arxiv_2604_21616` |
