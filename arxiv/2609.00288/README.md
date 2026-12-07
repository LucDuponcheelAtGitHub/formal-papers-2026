# Parameterising Gaussian Graphical Models (`arXiv:2609.00288v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jack Storror Carter, *Parameterising Gaussian Graphical Models* (`arXiv:2609.00288v1`).

## Formalization Notes

The following minor statement discrepancies were identified in `main.tex` (`arXiv:2609.00288v1`) and resolved with formal counterexamples and exact adjusted formulations under standard Lean axioms in `Papers.arxiv_2609_00288`.

1. **Characterization of `\sigma_i^2 = S_{ii}` solutions to the joint first-order conditions (Section 6.2, `main.tex:218`)**

   - **Source statement**: After introducing the first-order conditions in Eq. (4) (`\sigma_i = \sum_{j=1}^p S_{ij} K_{ij} / \sigma_j`), the text remarks: *"This is only satisfied at `\sigma_i^2 = S_{ii}` when `K = C^{-1}` (the global MLE), when `K = I_p` or some linear combination of the two."*
   - **Note**: Both directions of this characterization require refinement:
     1. A linear combination `K = a C^{-1} + b I_p` satisfies the first-order conditions at `\sigma_i^2 = S_{ii}` if and only if `a + b = 1` (`sigmaFOC_sqrt_diag_affine_iff` in `SigmaEstimation.lean`, with `not_sigmaFOC_double_inv_finTwo` giving an explicit positive-definite `2 \times 2` failure for `K' = 2 C^{-1} + I_2`). Moreover, even for non-trivial affine combinations with `a + b = 1` and `a, b \ne 0` (when `C \ne I_p`), `K` generally fails to be an inverse correlation matrix (`\mathrm{diag}(K^{-1}) \ne 1`): `not_isCorrelationMatrix_inv_convexComb_finTwo` verifies for `C_2 = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}` and `K_2 = \frac{1}{2} C_2^{-1} + \frac{1}{2} I_2` that `K_2 \succ 0` satisfies `SigmaFOC C_2 K_2 (fun _ \mapsto 1)`, yet `(K_2^{-1})_{00} = 14/15 \ne 1`.
     2. In dimension `p \ge 3`, there exist valid inverse correlation matrices `K` (`(K^{-1}) \succ 0` with unit diagonal) satisfying the first-order conditions at `\sigma_i^2 = S_{ii}` that are not any linear combination `a C^{-1} + b I_p`: `exists_invCorrMatrix_sigmaFOC_not_linearComb` constructs `3 \times 3` positive-definite correlation matrices `C_3` and `R_3` such that `K_3 = R_3^{-1}` satisfies `IsCorrelationMatrix K_3^{-1}` and `SigmaFOC C_3 K_3 (fun _ \mapsto 1)`, yet `\neg \exists a b, K_3 = a \cdot C_3^{-1} + b \cdot I_3`.
   - **Formalization**: `sigmaFOC_sqrt_diag_iff` in `Papers/arxiv_2609_00288/SigmaEstimation.lean` proves the exact equivalence `SigmaFOC S K (fun i \mapsto \sqrt{S_{ii}}) \iff \forall i, (\mathrm{cov2cor}(S) K)_{ii} = 1` and `sigmaFOC_sqrt_diag_affine_iff` proves the exact `a + b = 1` characterization for linear combinations `a C^{-1} + b I_p`, while `isCorrelationMatrix_inv_sigmaFOC_finTwo_iff` and `isCorrelationMatrix_inv_sigmaFOC_sqrt_diag_finTwo_iff` in `Papers/arxiv_2609_00288/SingularAndErrata.lean` show that restriction to `\{C, I_2\}` is exact for `2 \times 2` correlation matrices `R`.

2. **Sign condition for diagonal scaling invariance of `R` and `\Delta` (Section 2 & Section 3, `main.tex:112–120, 140–144`)**

   - **Source statement**: Under `Y_i = a_i + b_i X_i` with `b_i \ne 0`, the derivations write `\mathrm{Corr}(Y_i, Y_j) = \frac{b_i b_j \mathrm{Cov}(X_i, X_j)}{\sqrt{b_i^2 \mathrm{Var}(X_i) b_j^2 \mathrm{Var}(X_j)}} = \mathrm{Corr}(X_i, X_j)` and `\Delta(Y) = \mathrm{cov2cor}(b^{-1} \Theta b^{-1}) = \mathrm{cov2cor}(\Theta) = \Delta`.
   - **Note**: Simplifying `b_i b_j / \sqrt{b_i^2 b_j^2}` to `1` requires `b_i b_j > 0` (e.g. uniform sign `b_i > 0` for all `i`, or `b_i < 0` for all `i`). When coordinates are scaled with opposite signs (`b_i b_j < 0`), off-diagonal entries of `R` and `\Delta` flip sign (`cov2cor_scaleMatrix_ne_zero` and `negPartialCorr_scaleMatrix_ne_zero` in `Parameterisations.lean`, and counterexample `cov2cor_scaleMatrix_ne_zero_counterexample` in `SingularAndErrata.lean` with `b = (1, -1)`). Note that the variance inflation factors `\psi_i` remain invariant for all `b_i \ne 0` (`vifOfCovPrec_scaleMatrix` in `VarianceInflation.lean`).
   - **Formalization**: `cov2cor_scaleMatrix_of_mul_pos` and `negPartialCorr_scaleMatrix_of_mul_pos` (together with the positive-scale specializations `cov2cor_scaleMatrix_pos` and `negPartialCorr_scaleMatrix_pos`) in `Papers/arxiv_2609_00288/Parameterisations.lean` prove exact scale invariance under uniform-sign scaling (`\forall i j, 0 < b_i b_j`), while `cov2cor_scaleMatrix_eq_iff` and `negPartialCorr_scaleMatrix_eq_iff` give exact necessary and sufficient characterizations (`M_{ij} \ne 0 \implies b_i b_j > 0`).

## Source & Attribution

- **Title**: *Parameterising Gaussian Graphical Models*
- **Author(s)**: Jack Storror Carter
- **Copyright**: Copyright © 2026 Jack Storror Carter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.00288 (`arXiv:2609.00288v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, and proofs compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared canonical carriers from Mathlib, TauCeti, and PaperLib:

- The Section 7 existence threshold for VIF-penalised likelihood estimates under singular sample covariance (`PenalizedVifExistenceConjecture` in `SingularAndErrata.lean`, citing Carter & Molinari `arXiv:2510.25712` and `main.tex:261`) is an explicitly conjectured open statement in the source and is formalized as a named `Prop` predicate with a joint non-vacuity witness under standard Lean axioms.
- Two minor statement discrepancies in `main.tex` (`lines 112–120 & 140–144` regarding the uniform-sign condition for diagonal scaling invariance of `cov2cor` and `\Delta`, and `line 218` regarding `\sigma_i^2 = S_{ii}` solutions to Eq. (4)) are documented with formal counterexamples and sharp adjusted characterizations in [Formalization Notes](#formalization-notes).
- The empirical regularization-path simulation plots in Figure 1 (`main.tex:180–190`) are reflected mathematically via the exact extreme hub partial correlation matrix `hubNegPartialCorr` (including `p = 10` VIFs `\psi_0 = 10`, `\psi_i = 2`) and the `2 \times 2` GLASSO scale non-invariance theorem `glasso_not_scale_invariant`.

## Module Map

| Module | Paper Sections | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_00288/Parameterisations.lean` | Table 1, §§2–3 | `IsCorrelationMatrix`, `cov2cor`, `scaleMatrix`, `(\sigma^2, R)` & `(\theta, \Delta)` bijections, `R = \mathrm{cov2cor}(\Delta^{-1})` duality, `TauCeti.partialCorrelationGram` bridge |
| `Papers/arxiv_2609_00288/VarianceInflation.lean` | §§3–4, Eq. (3) | VIFs `\psi_i = (\Delta^{-1})_{ii} = \sigma_i^2 \theta_i = (R^{-1})_{ii}`, `\psi_i \ge 1`, `\Theta_{ii} = \mathrm{Var}(X_i \mid X_{-i})^{-1}`, `\psi_i = (1 - R_i^2)^{-1}`, `\Delta_{ij} = -\mathrm{Corr}(X_i, X_j \mid X_{-(i,j)})`, precision decomposition `\Theta_{ij} = \Delta_{ij} \sqrt{\psi_i \psi_j} / (\sigma_i \sigma_j)` |
| `Papers/arxiv_2609_00288/LogLikelihood.lean` | §§1–4, Eqs. (1)–(2) | GGM `CondIndepFun` / `IsPairwiseMarkov` via `\Delta` and `K`, affine scaling law, five log-likelihood equivalences, global MLEs `\hat{\Sigma} = S` and `\hat{\Theta} = S^{-1}`, Wishart / `\chi^2` / inverse-Wishart / inverse-gamma laws |
| `Papers/arxiv_2609_00288/HubAndRegression.lean` | §§1, 5, 6.3, 7, 8 | Penalised likelihood estimators, PCGLASSO & `log \theta` scale invariance vs. GLASSO scale non-invariance, VIF/variance penalty monotonicity, extreme hub VIFs (`\psi_0 = p`, `\psi_i = 2`), linear regression via Schur complements |
| `Papers/arxiv_2609_00288/SigmaEstimation.lean` | §6 (`§6.1–§6.3`) | Marginal estimation `(\sigma^2 = \mathrm{diag}(S))`, joint FOCs `SigmaFOC`, Schur–Oppenheim Hadamard `S \odot K \succ 0`, existence/uniqueness and global optimality of `jointEstSigmaSq`, constant trace `p`, general & `2 \times 2` shrinkage bounds, diagonal penalty inflation `S_{ii} + \lambda` vs. off-diagonal invariance `S_{ii}` |
| `Papers/arxiv_2609_00288/SingularAndErrata.lean` | §7, §§2–3 & §6.2 notes | Unboundedness on singular `S`, `singularEquicorr` (`p \ge 3`), failure of separable `\Delta` penalties, `max_i \psi_i \to \infty \iff \lambda_{\min}(\Delta) \to 0`, `PenalizedVifExistenceConjecture`, and `## Formalization Notes` counterexamples |
