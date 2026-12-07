# A Note on the Ratio and Inertia Bounds for the $k$-Independence Number (`arXiv:2606.01761`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No formalization notes were found in the compiled source `paper.tex` (`arXiv:2606.01761`, 2026-06-07; note that `paper.tex` includes a post-`v1` remark referencing feedback after the first arXiv version, while `SOURCE_LICENSE.txt` omits a `vN` suffix). All compiled definitions, propositions, corollaries, and theorems hold as stated when read with the paper's finite nonempty vertex set convention ($V = [n]$, $n \ge 1$) and extended real infimum (`⊤` in `WithTop ℝ` when the feasible polynomial set in $\mathcal{R}_k(G)$ is empty, namely when $n = 1$, $G$ is edgeless, or $k = 0$).

## Source & Attribution

- **Title**: *A note on the Ratio and Inertia Bounds for the $k$-Independence Number*
- **Author(s)**: Jun Gao, Jie Ma, Oleg Pikhurko
- **Copyright**: Copyright © 2026 Jun Gao, Jie Ma, Oleg Pikhurko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.01761 (`arXiv:2606.01761v2`, 2026-06-07); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory contains a complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the compiled mathematical content of `paper.tex` (`arXiv:2606.01761`), isolated in namespace `Papers.arxiv_2606_01761` and re-exported by [`Papers.arxiv_2606_01761`](Papers/arxiv_2606_01761/).

All theorems are stated on shared `SimpleGraph` and `Matrix` representations (`SimpleGraph.graphPower`, `SimpleGraph.distIndepNum`, `SimpleGraph.lovaszTheta`, `SimpleGraph.weightedAdjSet`, `SimpleGraph.adjEigenvalues`, `Matrix.IsHermitian.eigenvalues₀`), with no additional axioms or conjectures. Following standard finite-graph notation $V = [n]$ ($n \ge 1$), the polynomial spectral parameters (`polyDiagMax`, `polyDiagMin`, `acfInertiaBound`, `acfRatioBound`) assume `[Nonempty V]`, while the ratio bound $\mathcal{R}_k(G)$ takes values in `WithTop ℝ` (evaluating to `⊤` when no ratio-feasible polynomial exists, namely when $|V| = 1$, $G$ is edgeless, or $k = 0$). All main inequalities hold for every $k \in \mathbb{N}$ (in particular $k \ge 1$). Uncompiled `\hide{...}` blocks in `paper.tex` (such as `\label{lem: Weyl}` and `\eqref{eq:Theta=Max}`) are excluded; Weyl's inequalities themselves are already available in `TauCeti.Analysis.Matrix.Eigenvalues.Basic`. Note that `paper.tex` reflects a post-`v1` arXiv revision (referencing feedback received after the first version was posted), whereas the staged metadata (`SOURCE_LICENSE.txt`, `2026-06-07`) records `arXiv:2606.01761` without a `vN` suffix.

## Source-to-Lean Correspondence

| Source item (`paper.tex`) | Lean declaration (`Papers.arxiv_2606_01761`) | Module |
|:--- |:--- |:--- |
| $W(p)$, $w(p)$, $\lambda(p)$ (`\eqref{eq:wpWp}`) | `polyDiagMax`, `polyDiagMin`, `polyEigRestMin` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| $\mathcal{I}^p_k(G)$, $\mathcal{I}_k(G)$ (Inertia bound) | `polyInertiaBound`, `acfInertiaBound` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| $\mathcal{R}^p_k(G)$, $\mathcal{R}_k(G)$ (`\eqref{eq:ACF-ratio}`) | `IsRatioFeasiblePoly`, `polyRatioBound`, `acfRatioBound` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| $\mathcal{L}_G$, $\mathcal{L}^*_G$ (`\eqref{eq:Theta1}`, `\eqref{eq:Theta=Min}`) | `lovaszThetaMatSet`, `lovaszThetaStarMatSet` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| $n_{\ge 0}(G)$, $f(X,t)$, $\mathcal{H}^*_G$, $n^*_{\ge 0}(G)$ | `weightedInertiaBound`, `shiftInertiaScore`, `weightedAdjStarMatSet`, `weightedInertiaStarBound` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| Descending interlacing (`Section 2`) | `InterlacesDesc` | [`Defs.lean`](Papers/arxiv_2606_01761/Defs.lean) |
| PSD characterization via $\lambda_n(X) \ge 0$ | `posSemidef_iff_eigenvalues₀_last_nonneg` | [`SpectralPrelims.lean`](Papers/arxiv_2606_01761/SpectralPrelims.lean) |
| Corollary `cor: psd_perturbation` | `eigenvalues₀_add_le_of_posSemidef` | [`SpectralPrelims.lean`](Papers/arxiv_2606_01761/SpectralPrelims.lean) |
| Corollary `cor: rank1_interlace` | `interlacesDesc_add_of_posSemidef_rank_eq_one` | [`SpectralPrelims.lean`](Papers/arxiv_2606_01761/SpectralPrelims.lean) |
| Equivalence of $\vartheta(G)$ with `\eqref{eq:Theta1}` and `\eqref{eq:Theta=Min}` | `lovaszTheta_eq_sInf_lovaszThetaMatSet`, `lovaszTheta_eq_sInf_lovaszThetaStarMatSet` | [`SpectralPrelims.lean`](Papers/arxiv_2606_01761/SpectralPrelims.lean) |
| Theorem `th:Theta<Ratio`: $\vartheta(G^k) \le \mathcal{R}_k(G)$ | `lovaszTheta_graphPower_le_acfRatioBound` | [`LovaszThetaRatio.lean`](Papers/arxiv_2606_01761/LovaszThetaRatio.lean) |
| Theorem `thm:ACF-ratio`: $\alpha_k(G) \le \mathcal{R}_k(G)$ | `distIndepNum_le_acfRatioBound` | [`LovaszThetaRatio.lean`](Papers/arxiv_2606_01761/LovaszThetaRatio.lean) |
| Calderbank--Frankl bound $\alpha(G) \le n_{\ge 0}(G)$ | `indepNum_le_weightedInertiaBound` | [`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean) |
| Proposition `pr:inertia`: $n^*_{\ge 0}(G) = n_{\ge 0}(G)$ | `weightedInertiaStarBound_eq_weightedInertiaBound` | [`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean) |
| Theorem `th:Inertia`: $n_{\ge 0}(G^k) \le \mathcal{I}_k(G)$ | `weightedInertiaBound_graphPower_le_acfInertiaBound` | [`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean) |
| Theorem `thm:ACF-inertia`: $\alpha_k(G) \le \mathcal{I}_k(G)$ | `distIndepNum_le_acfInertiaBound` | [`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean) |

## Non-Vacuity & Sharpness Witnesses

- `distIndepNum_eq_acfRatioBound_top_fin_three` ([`LovaszThetaRatio.lean`](Papers/arxiv_2606_01761/LovaszThetaRatio.lean)): verifies on $K_3$ ($k = 1$, $2$-regular) that $\alpha_1(K_3) = \vartheta(K_3) = \mathcal{R}_1(K_3) = 1$.
- `weightedInertiaBound_top_fin_three_witness` ([`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean)): verifies on $K_3$ ($k = 1$) that $\alpha_1(K_3) = n_{\ge 0}(K_3) = n^*_{\ge 0}(K_3) = \mathcal{I}_1(K_3) = 1$.
- `distIndepNum_eq_acfInertiaBound_pathGraph_four_two` ([`WeightedInertia.lean`](Papers/arxiv_2606_01761/WeightedInertia.lean)): verifies on the non-regular path graph $P_4$ with $k = 2$ that $\alpha_2(P_4) = n_{\ge 0}(P_4^2) = n^*_{\ge 0}(P_4^2) = \mathcal{I}_2(P_4) = 2$.
