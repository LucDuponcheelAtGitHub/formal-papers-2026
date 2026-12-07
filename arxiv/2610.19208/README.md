# Pointwise Minimax Lower Bounds Under a Multi-Index Constraint (`arXiv:2610.19208v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nora Serdyukova, *"Pointwise minimax lower bounds under a multi-index constraint: the price of an unknown orientation"* (`arXiv:2610.19208v1`, 2026-10-13).

## Source & Attribution

- **Title**: *Pointwise minimax lower bounds under a multi-index constraint: the price of an unknown orientation*
- **Author**: Nora Serdyukova
- **Copyright**: Copyright © 2026 Nora Serdyukova (retained under the Creative Commons license below)
- **Source**: [arXiv:2610.19208v1](https://arxiv.org/abs/2610.19208) (formalized version: `arXiv:2610.19208v1`, `multi-index_reg_submission_1.tex`, 2026-10-13)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper and this adapted work are provided as-is without warranties of any kind, as set out in Section 5 of CC BY 4.0 ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2610_19208/` (along with `Papers/arxiv_2610_19208.lean`, this `README.md`) are an AI-generated Lean 4 formalization adapted from the source preprint. Mathematical definitions, assumptions, theorems, proposition, and proofs have been translated and machine-checked in Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope & Foundations

This formalization is complete, `sorry`-free, and machine-checked in Lean 4 using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms or external theorem assumptions.

Every formalizable definition, assumption, theorem, and proposition in `multi-index_reg_submission_1.tex` (`arXiv:2610.19208v1`) is formalized on canonical Euclidean, matrix, and measure-theoretic types:

- **Anisotropic Hölder–Nikol'skii classes $\mathbb{H}_m(\boldsymbol{\beta}, L)$** (`PaperLib.Analysis.Holder.Anisotropic`): pure coordinate iterated partial derivatives $D_k^l g$ (`EuclideanSpace.coordIterDeriv`), the strict floor $\lfloor \beta_k \rfloor_<$ (`Real.strictFloorNat`), directional continuity/supremum/Hölder bounds (`EuclideanSpace.IsAnisotropicHolder`), anisotropic rescaling/translation invariance, permutation invariance, smooth tensor-product bump functions, and orthogonal-group bounds for $0 < \beta \le 1$.
- **Many-hypotheses $\chi^2$ minimax lower bound** (`PaperLib.Statistics.Nonparametric.ManyHypotheses`): general $N$-hypothesis KLP / Lepski–Serdyukova lower bound (`ProbabilityTheory.many_hypotheses_chiSq_lower_bound`, `ProbabilityTheory.minimax_erisk_ge_of_many_hypotheses_chiSq_measurable`) in $\mathbb{R}_{\ge 0}^\infty$ (`estimatorLpERisk`) and real Bochner $L^r$-risk (`estimatorLpRisk`).
- **Multi-index regression model and statistical assumptions** (`Papers.arxiv_2610_19208.Model`): Stiefel matrices $\mathcal{V}_{m, d}$, multi-index classes $\mathbb{F}_{m, d}(\boldsymbol{\beta}, L)$, harmonic smoothness $\gamma$, minimax rate $\psi_n(\gamma, L)$, i.i.d. regression sampling laws, pointwise $L^r$-risk, noise $\chi^2$-shift and projected-density assumptions, sample likelihood-ratio cross-moment bounds, and joint Gaussian witnesses.
- **Common bump construction and KLP reduction** (`Papers.arxiv_2610_19208.Construction`): scaling exponents $a, a_k$, smooth bump $W \in \mathbb{H}_m(\boldsymbol{\beta}, 1)$, scaled hypotheses $F_V$, diagonal $L^2(\mu_X)$-bound, choice of $\mathfrak{a}$, KLP cross-moment reduction with $\kappa > 0$ independent of $n$ and $L$, Jordan lower bound on the angle grid, linear change-of-variables, and $2 \times 2$ block-diagonal determinant lemmas.
- **Theorem 1 ($1 \le m < d$, dimension reduction)** (`Papers.arxiv_2610_19208.SmallDim`): both $d / 2 \le m < d$ and $1 \le m < d / 2$ regimes, extended-real and real Bochner $L^r$ minimax lower bounds, and concrete Gaussian witnesses.
- **Theorem 2 ($m = d$, anisotropic full dimension)** (`Papers.arxiv_2610_19208.FullDim`): permutation reduction to $\beta_0 < \beta_1$, planar rotation construction, extended-real and real Bochner $L^r$ minimax lower bounds, and concrete Gaussian witnesses.
- **Proposition 1 ($m = d$, isotropic link with $0 < \beta \le 1$)** (`Papers.arxiv_2610_19208.Isotropic`): class inclusion sandwich, minimax risk sandwich, rate transfer, concrete Stone (1980) $n^{-\beta/(2\beta+d)}$ upper and lower bounds for $1 \le r \le 2$ (instantiated on Gaussian design/noise), and strict-inclusion separation witnesses on $\mathbb{R}^2$.

## Module & Source Mapping

All declarations in `Papers/arxiv_2610_19208/*.lean` live inside `namespace Papers.arxiv_2610_19208`.

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §2 (`def:holder`), $\mathbb{H}_m(\boldsymbol{\beta}, L)$ | [`PaperLib.Analysis.Holder.Anisotropic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Holder/Anisotropic.lean) | `Real.strictFloorNat`, `EuclideanSpace.IsAnisotropicHolder`, `EuclideanSpace.anisotropicHolderClass`, `EuclideanSpace.exists_pos_product_bump_isAnisotropicHolder` |
| §3.1 (`lem:KLP`) | [`PaperLib.Statistics.Nonparametric.ManyHypotheses`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Nonparametric/ManyHypotheses.lean) | `ProbabilityTheory.klpMinimaxFactor`, `ProbabilityTheory.many_hypotheses_chiSq_lower_bound`, `ProbabilityTheory.minimax_erisk_ge_of_many_hypotheses_chiSq_measurable` |
| §2 (`def:class`, `ass:noise`, `ass:design`), §3.2 (`eq:EZZ`) | [`Papers.arxiv_2610_19208.Model`](Papers/arxiv_2610_19208/Model.lean) | `stiefelMatrices`, `multiIndexClass`, `harmonicSmoothness`, `multiIndexMinimaxRate`, `HasPositiveNoiseDensity`, `HasNoiseRatioBound`, `HasBoundedProjectedDensities`, `integral_sampleLR_mul_le_exp` |
| §3.2 (`sec:construction`, `eq:exponents`–`eq:sin`) | [`Papers.arxiv_2610_19208.Construction`](Papers/arxiv_2610_19208/Construction.lean) | `constrA`, `constrAK`, `scaledRegressionHyp`, `minimax_erisk_ge_of_cross_moment_tendsto`, `two_div_pi_N_le_abs_sin_angleGrid_sub`, `abs_det_fromBlocks_twoBlockDiag` |
| §2 (`th:m<d`), §3.3 | [`Papers.arxiv_2610_19208.SmallDim`](Papers/arxiv_2610_19208/SmallDim.lean) | `smallDimMatrix`, `pointwise_minimaxERisk_lower_bound_of_lt`, `pointwise_minimaxRisk_lower_bound_of_lt`, `pointwise_minimax_lower_bound_lt_gaussian_witness` |
| §2 (`th:m=d`), §3.4 | [`Papers.arxiv_2610_19208.FullDim`](Papers/arxiv_2610_19208/FullDim.lean) | `fullDimRotMatrix`, `pointwise_minimaxERisk_lower_bound_of_eq`, `pointwise_minimaxRisk_lower_bound_of_eq`, `pointwise_minimax_lower_bound_eq_gaussian_witness` |
| §2 (`prop:iso`), §3.5 | [`Papers.arxiv_2610_19208.Isotropic`](Papers/arxiv_2610_19208/Isotropic.lean) | `isotropic_multiIndexClass_sandwich`, `isotropic_minimaxERisk_sandwich`, `isotropic_minimaxRate_transfer`, `isotropic_stone_minimaxRate_of_bounded_design`, `isotropic_stone_gaussian_witness` |
| Root module | [`Papers.arxiv_2610_19208`](Papers/arxiv_2610_19208/) | Re-exports `Model`, `Construction`, `SmallDim`, `FullDim`, and `Isotropic` |
