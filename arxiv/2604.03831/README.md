# Formalization of *SVD Provably Denoises Nearest Neighbor Data* (`arXiv:2604.03831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package contains a complete, `sorry`-free Lean 4 formalization of Ravindran Kannan, Kijun Shin, and David Woodruff, *SVD Provably Denoises Nearest Neighbor Data* (`arXiv:2604.03831`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All algorithmic results (Algorithm 1, Theorem 1.1, Lemmas 2.1--2.7, Corollary 2.8, and the Section 2.3 $K$-nearest-neighbors guarantee), all cited analytical tools (Wedin's $\sin \Theta$ theorem, Rudelson--Vershynin Gaussian matrix spectral norm concentration via Gaussian Log-Sobolev and Sudakov--Fernique, and Laurent--Massart $\chi^2$ concentration), and all information-theoretic lower bounds (Lemmas 3.1 and 3.2) are proved in full from `Mathlib`, `TauCeti`, and `PaperLib.LinearAlgebra.Matrix.OrderedSVD`.

## Source & Attribution

- **Title**: *SVD Provably Denoises Nearest Neighbor Data*
- **Author(s)**: Ravindran Kannan, Kijun Shin, David Woodruff
- **Copyright**: Copyright © 2026 Ravindran Kannan, Kijun Shin, David Woodruff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03831 (`arXiv:2604.03831v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of `arXiv:2604.03831`, two minor discrepancies in the compiled source statements were identified, verified via public counterexample theorems under standard Lean axioms in [`Counterexamples.lean`](Papers/arxiv_2604_03831/Counterexamples.lean) and [`LargeEpsCounterexample.lean`](Papers/arxiv_2604_03831/LargeEpsCounterexample.lean), and paired with sharp repairs that preserve the paper's full algorithmic theory:

1. **Half-index alignment in Lemma 2.1 (`main.tex:188,193`) and Corollary 2.8 (`main.tex:268`).**
   In the first half of Lemma 2.1 (`main.tex:188`), the statement assumes $\operatorname{rank}(B^{(1)}) = k$ while the error bound on `main.tex:191` divides by $s_k(B^{(2)})$ (corresponding to the empirical SVD subspace $U^{(2)}$ computed from the second half $A^{(2)}[1, n/2]$); symmetrically, the second half (`main.tex:193`) writes $\operatorname{rank}(B^{(2)}) = k$ alongside $s_k(B^{(1)})$. Similarly, Corollary 2.8 (`main.tex:268`) writes $s_k(B^{(1)})$ in the noise bound for approximating first-half distances via $U^{(2)}$. As proved by `Papers.arxiv_2604_03831.corollary_sigma_limit_literal_counterexample` (at $n = d = 16$, $k = 3 \ge \ln 16$, $\varepsilon = 1$, $\sigma = 1/300$, with both halves of exact rank $3$, $s_3(B^{(1)}[1,8]) \ge 1$, and $s_3(B^{(2)}[1,8]) = 10^{-4}$), bounding $\sigma$ in terms of $s_k(B^{(1)})$ does not prevent $U^{(2)}$ from being noise-dominated, causing the claimed $1 - \frac{1}{2n}$ probability to fail. Aligning the rank and singular-value hypotheses with the half used to compute the SVD ($\operatorname{rank}(B^{(2)}[1,n/2]) = k$ and $s_k(B^{(2)}[1,n/2])$ for the first half, and symmetrically for the second half) matches Lemmas 2.4, 2.6, and Theorem 1.1 and yields full proofs of Lemma 2.1 (`lemma_norm_estimation_first`, `lemma_norm_estimation_second`, `lemma_norm_estimation`) and Corollary 2.8 (`corollary_sigma_limit_first`, `corollary_sigma_limit_second`) for all even $n = 2m \ge 4$.

2. **Approximation parameter range in Theorem 1.1 (`main.tex:150-155,285`) and Section 2.3 $K$-NN (`main.tex:319-332`).**
   Theorem 1.1 (`main.tex:153`) is stated for arbitrary $\varepsilon > 0$, while its proof (`main.tex:285`) deduces $\|B^{(1)} x_{j^*}\| \le (1 + \varepsilon)\|B^{(1)} x_1\|$ from Corollary 2.8's $(1 \pm \varepsilon/3)$ squared-distance estimates via $(1 + \varepsilon/3)/(1 - \varepsilon/3) \le (1 + \varepsilon)^2$ (and in fact writes $(1 + \varepsilon)$ rather than $(1 + \varepsilon)^2$ on the squared norms). The sharp algebraic condition for $(1 + \varepsilon/3)/(1 - \varepsilon/3) \le (1 + \varepsilon)^2$ with $1 - \varepsilon/3 > 0$ is $\varepsilon^2 - \varepsilon \le 4$, i.e. $0 < \varepsilon \le (1 + \sqrt{17})/2 \approx 2.5615$ (covering all $0 < \varepsilon \le 2$). Moreover, Theorem 1.1 does not hold verbatim for unbounded $\varepsilon > 0$: `Papers.arxiv_2604_03831.thm_main_large_eps_counterexample` constructs an explicit instance ($n = d = 2^{90}$, $k = 63 \ge \ln n$, $\varepsilon = 2^{57}$, $\sigma = 2^{21}$, both halves of rank $63$) satisfying every standing and local hypothesis of Theorem 1.1 on which Algorithm 1 returns a $(1 + \varepsilon)$-approximate nearest neighbor with probability strictly below $1 - \frac{1}{n}$. In the formalization, Corollary 2.8 (`corollary_sigma_limit_first`, `corollary_sigma_limit_second`) holds for all $\varepsilon > 0$, while Theorem 1.1 (`thm_main`) and the Section 2.3 $K$-NN guarantee (`thm_knn`) are proved under the sharp condition $0 < \varepsilon$ and $\varepsilon^2 - \varepsilon \le 4$.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2604_03831`.

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Algorithm 1 (`alg:main`, `main.tex:128-146`) | `svdNNS`, `svdProjectedNormSq`, `svdProjectedNormSq_svdNNS_le` | `Defs.lean` |
| Theorem 1.1 (`thm:main`, `main.tex:150-155`) | `thm_main` (plus `thm_main_large_eps_counterexample`, `thm_main_nondegenerate_witness`) | `MainTheorems.lean`, `LargeEpsCounterexample.lean`, `Witnesses.lean` |
| Lemma 2.1 (`lemma:norm-estimation`, `main.tex:188-201`) | `lemma_norm_estimation_first`, `lemma_norm_estimation_second`, `lemma_norm_estimation` | `MainTheorems.lean` |
| Equation (2) (`main.tex:209-217`) | `inner_proj_sub_proj_eq_neg_norm_sq`, `norm_sq_proj_add_decomp` | `Defs.lean` |
| Lemma 2.2 (`lemma:perturb-spectral-bound`, `main.tex:223-228`) | `subspaceSinAngle`, `subspaceSinAngle_eq_spectralOpNorm_proj_sub`, `lemma_perturb_spectral_bound` | `Defs.lean` |
| Lemma 2.3 (`lemma:gaussian-matrix-norm`, `main.tex:232-236`) | `lemma_gaussian_matrix_norm`, `gaussian_matrix_spectralOpNorm_tail_sharp` | `GaussianMatrixNorm.lean` |
| Lemma 2.4 (`lemma:second-term`, `main.tex:238-242`) | `lemma_second_term` | `TermLemmas.lean` |
| Lemma 2.5 (`lemma:third-term`, `main.tex:244-247`) | `lemma_third_term` | `TermLemmas.lean` |
| Lemma 2.6 (`lemma:fourth-term`, `main.tex:250-254`) | `lemma_fourth_term` | `Lemma26.lean` |
| Lemma 2.7 (`lemma:fifth-term`, `main.tex:256-261`) | `lemma_fifth_term` | `TermLemmas.lean` |
| Corollary 2.8 (`corollary:sigma-limit`, `main.tex:266-273`) | `corollary_sigma_limit_first`, `corollary_sigma_limit_second` (plus `corollary_sigma_limit_literal_counterexample`) | `MainTheorems.lean`, `Counterexamples.lean` |
| Section 2.3 $K$-NN (`main.tex:319-332`) | `thm_knn`, `knn_order_approx_of_sq_dist_bounds` | `MainTheorems.lean`, `Defs.lean` |
| Lemma 3.1 (`lemma:k-impossibility`, `main.tex:354-357`) | `lemma_k_impossibility`, `lemma_k_impossibility_tendsto` | `LowerBounds.lean` |
| Lemma 3.2 (`lemma:eps-impossibility`, `main.tex:364-367`) | `lemma_eps_impossibility`, `lemma_eps_impossibility_tendsto` | `LowerBounds.lean` |

## Module Structure

- [`Papers/arxiv_2604_03831.lean`](Papers/arxiv_2604_03831/): root re-export of all 13 submodules.
- [`Defs.lean`](Papers/arxiv_2604_03831/Defs.lean): semi-random half-splitting definitions, `kthSingVal`, Algorithm 1 (`svdNNS`), Equation (2), deterministic ANN/$K$-NN reductions, and Lemma 2.2 (principal-angle characterization and Wedin perturbation bound).
- [`ChiSquaredAndMills.lean`](Papers/arxiv_2604_03831/ChiSquaredAndMills.lean): Laurent--Massart $\chi^2$ tail bounds, Gaussian Mills' ratio, and fixed-subspace Gaussian projection tails.
- [`LowerBounds.lean`](Papers/arxiv_2604_03831/LowerBounds.lean): exact Gaussian KL divergence, Pinsker testing bounds, and Section 3 lower bounds (Lemmas 3.1 and 3.2).
- [`GaussianConcentration.lean`](Papers/arxiv_2604_03831/GaussianConcentration.lean): Gaussian Log-Sobolev inequality, Herbst argument, and sharp Lipschitz Gaussian concentration on `EuclideanSpace`.
- [`SudakovFernique.lean`](Papers/arxiv_2604_03831/SudakovFernique.lean): finite-index Sudakov--Fernique comparison inequality via Gaussian rotation interpolation.
- [`GaussianMatrixNorm.lean`](Papers/arxiv_2604_03831/GaussianMatrixNorm.lean): expected Gaussian matrix spectral norm bounds, Lemma 2.3 (Rudelson--Vershynin), and 3-block joint Gaussian concentration.
- [`SubspaceMeasurability.lean`](Papers/arxiv_2604_03831/SubspaceMeasurability.lean): almost-sure singular-value separation (`ae_kthSingVal_lt`), Borel measurability of the SVD projector (`topLeftProjMeas`), and Fubini half-split conditioning bridges.
- [`TermLemmas.lean`](Papers/arxiv_2604_03831/TermLemmas.lean): Gaussian half-splitting laws, Lemmas 2.4, 2.5, and 2.7 (with exact literal constant `3` for all even $n \ge 4$).
- [`Lemma26.lean`](Papers/arxiv_2604_03831/Lemma26.lean): Lemma 2.6 with exact literal constant `4` for all even $n \ge 2$ via 3-block SVD-coordinate perturbation and Gaussian concentration.
- [`MainTheorems.lean`](Papers/arxiv_2604_03831/MainTheorems.lean): Lemma 2.1, Corollary 2.8, Theorem 1.1, and the Section 2.3 $K$-NN guarantee.
- [`Counterexamples.lean`](Papers/arxiv_2604_03831/Counterexamples.lean): shared counterexample infrastructure and public disproof for the swapped-half discrepancy (`corollary_sigma_limit_literal_counterexample`).
- [`LargeEpsCounterexample.lean`](Papers/arxiv_2604_03831/LargeEpsCounterexample.lean): public disproof for unbounded $\varepsilon > 0$ in Theorem 1.1 (`thm_main_large_eps_counterexample`).
- [`Witnesses.lean`](Papers/arxiv_2604_03831/Witnesses.lean): non-degenerate joint non-vacuity witnesses (`thm_main_nondegenerate_witness`, `lower_bounds_nondegenerate_witness`).
