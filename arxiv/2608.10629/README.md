# Spectral Gap of the Normalized Distance Laplacian (`arXiv:2608.10629`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hitesh Kumar and Kamal Lochan Patra,
*Spectral gap of the normalized distance Laplacian* (`arXiv:2608.10629`), proving all results under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source preprint: Hitesh Kumar and Kamal Lochan Patra,
*Spectral gap of the normalized distance Laplacian* (`arXiv:2608.10629`, `NDL.tex`).

None.

## Source & Attribution

- **Title**: *Spectral gap of the normalized distance Laplacian*
- **Author(s)**: Hitesh Kumar, Kamal Lochan Patra
- **Copyright**: Copyright © 2026 Hitesh Kumar, Kamal Lochan Patra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.10629 (`arXiv:2608.10629v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a connected finite simple graph $G = (V, E)$ of order $n = |V| \ge 2$ with distance matrix
$\mathcal{D}(G)$, vertex transmissions $t(u) = \sum_{v \in V} \operatorname{dist}(u, v)$,
maximum transmission $t_{\max}(G) = \max_{u \in V} t(u)$, and normalized distance Laplacian
$\mathcal{D}^{\mathcal{L}}(G) = T(G)^{-1/2}(T(G) - \mathcal{D}(G))T(G)^{-1/2}$ with ascending
eigenvalues $0 = \partial_1(G) < \partial_2(G) \le \dots \le \partial_n(G)$, the paper proves:

1. **Theorem 1.3** (`spectral_gap_main`):
   $$\partial_2(G) \ge \frac{2}{3} + \frac{4}{3\,t_{\max}(G)},$$
   with equality if and only if $G \cong K_{m,m}$ for some $m \ge 1$.
2. **Resolution of Conjecture 1.2** (`conjecture_spectral_gap`, `spectral_gap_gt_two_thirds`):
   $\partial_2(G) > \frac{2}{3}$ for every connected finite graph of order at least $2$, with
   asymptotic tightness $\partial_2(K_{m,m}) = \frac{2}{3} + \frac{4}{3(3m - 2)} \to \frac{2}{3}$
   as $m \to \infty$ (`tendsto_spectral_gap_completeBipartiteGraph_same`).
3. **Finite metric space extension (§1.3)** (`metric_spectral_gap_lower_bound`):
   For any finite metric space $(X, d)$ with $|X| \ge 2$, minimum pairwise separation
   $\delta(X) = \min_{u \ne v} d(u, v)$, and maximum transmission $t_{\max}(X)$,
   $$\partial_2(X, d) \ge \frac{2}{3} + \frac{4\,\delta(X)}{3\,t_{\max}(X)} > \frac{2}{3}.$$

In §1.3, the authors also pose an open conjecture (Conjecture 1.4) proposing that among connected
graphs of order $n$, the $\partial_2$-minimizers are $K_{m,m}$ for $n = 2m$ and $K_{m,m+1}$ for
$n = 2m + 1$; this open problem is not proved in the paper.

## Module Map

| Module | Contents |
|---|---|
| `Papers/arxiv_2608_10629.lean` | Top-level export of all modules for `arXiv:2608.10629` |
| `Papers/arxiv_2608_10629/QuadraticForm.lean` | §1.1 eq. `(1.1)` kernel characterization and $\partial_2(G) > 0$; §2 Claim 2.1 (`claim_T_D_inequality`), `quad_decomposition`, `two_mul_dotProduct_distanceMatrix_sub_self_ge`, and equality characterization (`completeBipartite_of_claim_T_D_equality`) |
| `Papers/arxiv_2608_10629/SpectralGap.lean` | §2 Claim 2.2 (`claim_inequality_proof`), exact transmissions and eigenspace equations for $K_{m,m}$, Claim 2.3 (`claim_equality_analysis`), Theorem 1.3 (`spectral_gap_main`), Conjecture 1.2 resolution, Byrne–Johnston–Schildkraut–Tait corollary, and asymptotic limit $\partial_2(K_{m,m}) \to 2/3$ |
| `Papers/arxiv_2608_10629/MetricExtension.lean` | §1.3 finite metric space quadratic inequality and spectral gap bound (`metric_spectral_gap_lower_bound`, `two_div_three_lt_metric_normDistLapSpectralGap`), two-point equality and three-point `{0, 1, 2}` witnesses, and shortest-path metric specialization (`le_normDistLapEigenvalue_one_of_metric`) |

## Paper-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2608_10629` on canonical `SimpleGraph` and
`MetricSpace` carriers (`PaperLib.Combinatorics.DistanceSpectrum.NormalizedLaplacian`,
`PaperLib.Combinatorics.DistanceSpectrum.MetricLaplacian`).

| Source item (`NDL.tex`) | Lean declaration |
|---|---|
| §1.1 eq. `(1.1)` kernel & $\partial_2(G) > 0$ | `dotProduct_distLapMatrix_mulVec_eq_zero_iff_const`, `normDistLapEigenvalue_one_pos` |
| §1.2 Theorem 1.1 (Byrne et al. 2025) | `spectral_gap_ge_byrne_johnston_schildkraut_tait` |
| §1.2 Conjecture 1.2 | `conjecture_spectral_gap`, `spectral_gap_gt_two_thirds` |
| §1.2 Theorem 1.3 | `spectral_gap_main` |
| §1.2 Asymptotic limit $\partial_2(K_{m,m}) \to 2/3$ | `normDistLapEigenvalue_one_completeBipartiteGraph_same`, `tendsto_spectral_gap_completeBipartiteGraph_same` |
| §1.3 Finite metric space extension | `four_mul_minSepDist_mul_le_sub_three_distMatrix`, `metric_spectral_gap_lower_bound`, `two_div_three_lt_metric_normDistLapSpectralGap`, `le_normDistLapEigenvalue_one_of_metric` |
| §2 Claim 2.1 | `quad_decomposition`, `two_mul_dotProduct_distanceMatrix_sub_self_ge`, `claim_T_D_inequality` |
| §2 Claim 2.2 | `dotProduct_transmissionMatrix_le_maxTransmission_mul`, `claim_inequality_proof` |
| §2 Claim 2.3 | `completeBipartite_of_claim_T_D_equality`, `claim_equality_analysis` |
