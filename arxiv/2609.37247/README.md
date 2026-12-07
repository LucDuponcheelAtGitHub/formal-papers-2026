# TAPS: Target-Aware Permanent Sampling for Graph Diffusion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *TAPS: Target-Aware Permanent Sampling for Graph Diffusion*
- **Author(s)**: Michelle Lin, Laura P. Schaposnik
- **Copyright**: Copyright © 2026 Michelle Lin, Laura P. Schaposnik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37247 (`arXiv:2609.37247v1`, source `.tex` dated 2026-09-26; arXiv record dates 2026-09-29 / 2026-09-30); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical framework and all theoretical propositions of *TAPS: Target-Aware Permanent Sampling for Graph Diffusion* (`arXiv:2609.37247v1`, Section 2, together with the graph-construction, redundancy-diagnostic, and deployment-partition definitions in Sections 3–4), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms. Empirical case studies on regulatory air-quality datasets (Sections 3–4 tables and bootstrap intervals) are outside the scope of theorem formalization, whereas every analytical formula and operator defined in those sections is formalized.

## Module Map

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [`GraphDiffusion.lean`](Papers/arxiv_2609_37247/GraphDiffusion.lean) | Weighted adjacency `W`, degree `D`, Laplacian `L = D - W`, ordered graph-Fourier eigendecomposition `L = U Λ Uᵀ` with `0 = λ_0 < λ_1 ≤ ⋯ ≤ λ_{n-1}` on connected graphs, retained `K`-mode eigenbases `(U_K, Λ_K)`, heat semigroup `e^{-t L}`, and empirical/environmental similarity `ResistorNetwork` constructors | Section 2.1 (Eqs. (1)–(3)), Sections 3.2, 3.3 (Eq. (27)), and 4.6 |
| [`TargetRecovery.lean`](Papers/arxiv_2609_37247/TargetRecovery.lean) | Per-vertex repeated-observation blocks `R_v`, stacked measurement matrix `B_S`, target functional `F_{τ,c}(x_0) = g_{τ,c}^T α`, exact target recovery equivalence (Proposition 2.1), noisy worst-case linear MSE identity, target-span error `e_{\mathrm{tar}}(S)`, and full-state identification lower bounds `|S| ≥ \max\{\lceil K/r \rceil, \mu_{\max}\}` (Proposition 2.2) | Section 2.1 (Eqs. (4)–(5)), Section 2.2 (Eqs. (6)–(8), Propositions 2.1 and 2.2) |
| [`StableRisk.lean`](Papers/arxiv_2609_37247/StableRisk.lean) | Tikhonov-regularized target objective `J_\beta(S)` and unique minimizing estimator `w_\beta` (Proposition 2.3), normalized risk decomposition `r_\beta(S; g_{\tau,c})^2 = b_\beta(S)^2 + a_\beta(S)^2`, target versus worst-direction full-state risk bound `r_\beta(S; g_{\tau,c}) ≤ r_{\mathrm{full},\beta}(S)` (Proposition 2.4), effective target dimension `d_{\mathrm{eff}}(\delta)`, and row-augmentation monotonicity | Section 2.3 (Eqs. (9)–(14), Propositions 2.3 and 2.4) |
| [`MarginalGain.lean`](Papers/arxiv_2609_37247/MarginalGain.lean) | Schedule-nesting monotonicity for `e_{\mathrm{tar}}`, `r_\beta`, and `r_{\mathrm{full},\beta}` (Proposition 2.5), regularized information matrix `C_S`, Woodbury rank-`r` inverse update, marginal-gain factorization `r_\beta(S)^2 - r_\beta(S ∪ {v})^2 = A_v(S) η_v(S)` with `0 ≤ η_v(S) ≤ 1` (Proposition 2.6), greedy TAPS (`c`-optimal equivalence), raw-response ablation, D-optimal and ridge-leverage scores, Woodbury correction signatures `s_v(S)`, pairwise interaction `κ_{uv}(S)`, deployment mass `π_v`, prospective excess-risk ratio, and concrete connected-graph joint non-vacuity verification | Section 2.3 (Proposition 2.5), Section 2.4 (Eqs. (15)–(18)), Section 2.5 (Eqs. (19)–(25), Proposition 2.6), Section 3.2 (Eq. (26)), Section 4.3 (Eqs. (28)–(32)), and Section 4.6 |

## Key Formalized Statements

- **Exact target recovery (`Papers.arxiv_2609_37247.exact_target_recovery_iff`, Proposition 2.1)**: In the noiseless model `y = B_S α`, a linear estimator `w^T y` recovers `F_{τ,c}(x_0) = g_{τ,c}^T α` for all `α ∈ ℝ^K` if and only if `g_{τ,c} ∈ \operatorname{range}(B_S^T)`, equivalently `∃ w, B_S^T w = g_{τ,c}`.
- **Full-state identification lower bounds (`Papers.arxiv_2609_37247.full_state_lower_bounds`, Proposition 2.2)**: If `B_S` is injective on `ℝ^K` with `r = |\mathcal{T}|` readings per installed location, then `|S| ≥ \max\{\lceil K/r \rceil, \mu_{\max}\}`, established via the rank-one outer-product structure of each eigenspace block `R_v^{(\lambda)}`.
- **Regularized target risk (`Papers.arxiv_2609_37247.regTargetRiskVal_eq`, Proposition 2.3)**: For `β > 0`, `w_\beta = (B_S B_S^T + β I)^{-1} B_S g_{\tau,c}` uniquely minimizes `\|B_S^T w - g_{\tau,c}\|_2^2 + β \|w\|_2^2`, with minimum `J_\beta(S) = β g_{\tau,c}^T (B_S^T B_S + β I)^{-1} g_{\tau,c}`.
- **Target versus full-state risk (`Papers.arxiv_2609_37247.normTargetRisk_le_fullStateRisk`, Proposition 2.4)**: For `β > 0` and every nonzero `g_{\tau,c}`, `r_\beta(S; g_{\tau,c}) ≤ r_{\mathrm{full},\beta}(S)`.
- **Additional repeated observations (`Papers.arxiv_2609_37247.targetSpanError_antitone_schedule`, `Papers.arxiv_2609_37247.normTargetRiskSet_antitone_schedule`, `Papers.arxiv_2609_37247.fullStateRiskSet_antitone_schedule`, Proposition 2.5)**: For `𝒯 ⊆ 𝒯'` and `β > 0`, `e_{\mathrm{tar},\mathcal{T}'}(S) ≤ e_{\mathrm{tar},\mathcal{T}}(S)`, `r_{\beta,\mathcal{T}'}(S; g_{\tau,c}) ≤ r_{\beta,\mathcal{T}}(S; g_{\tau,c})`, and `r_{\mathrm{full},\beta,\mathcal{T}'}(S) ≤ r_{\mathrm{full},\beta,\mathcal{T}}(S)`.
- **Marginal-gain factorization (`Papers.arxiv_2609_37247.marginal_gain_factorization`, `Papers.arxiv_2609_37247.finiteUpdateCorrection_nonneg`, `Papers.arxiv_2609_37247.finiteUpdateCorrection_le_one`, Proposition 2.6)**: For `β > 0`, `g_{\tau,c} ≠ 0`, and `v ∉ S`, `r_\beta(S; g_{\tau,c})^2 - r_\beta(S ∪ {v}; g_{\tau,c})^2 = A_v(S) η_v(S)` with `0 ≤ η_v(S) ≤ 1`.

## Formalization Notes

- **Fidelity and scope**: All six theoretical propositions (Propositions 2.1–2.6) and all analytical definitions from Sections 2–4 of `arXiv:2609.37247v1` are formalized faithfully under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no mathematical divergences. Empirical air-quality case studies, tables, figures, and bootstrap intervals in Sections 3–4 are outside the scope of theorem formalization.
- **Version provenance**: This formalization targets `arXiv:2609.37247v1` (whose LaTeX source header carries the draft date `2026-09-26`, with arXiv submission/update metadata dated `2026-09-29` / `2026-09-30`).
