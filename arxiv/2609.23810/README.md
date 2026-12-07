# Blind Error Estimation for CUR Approximation (`arXiv:2609.23810`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the paper *Blind error estimation for CUR approximation* (`arXiv:2609.23810`, staged 2026-09-20 source) by Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard.

## Formalization Notes

Formalization of *Blind error estimation for CUR approximation* (`arXiv:2609.23810`, staged 2026-09-20 source) by Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard.

None.

## Source & Attribution

- **Title**: *Blind error estimation for CUR approximation*
- **Authors / Creators**: Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard
- **Source**: https://arxiv.org/abs/2609.23810 (`arXiv:2609.23810v1`, 2026-09-20)
- **Copyright**: Copyright © 2026 Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard (retained under the Creative Commons license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source material and this adapted work are provided "as-is" without warranties of any kind (Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2609_23810.lean` and `Papers/arxiv_2609_23810/*.lean`), and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement Notice**: No endorsement by the original authors or their institutions is implied.

## Scope

- **Foundations**: All formal results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and no extra axioms.
- **Formalized coverage**: Every mathematical theorem, lemma, corollary, exact variance/bias identity, minimax query lower bound, and uncertainty-quantification procedure in Sections 2–5 of the compiled preprint is formalized directly on canonical matrices (`Matrix`), Moore–Penrose pseudoinverses (`Matrix.pinv`), CUR/Nyström decompositions (`Matrix.pinvCurApprox`, `Matrix.genNystromApprox`), measure-theoretic probability (`HasSubgaussianMGF`, `ProbabilityTheory.horvitzThompsonEst`, `ProbabilityTheory.bootstrapSampleLaw`), and adaptive query decision trees (`QueryComplexity.DTree`).
- **Omitted / non-formal material**: Empirical experiments, synthetic/spectro-microscopy datasets, figures, and coverage tables in Section 6 are outside the scope of this formalization. In Section 5.1, the motivating asymptotic normality of the Horvitz–Thompson estimator (citing Berger 1998 as the sample size grows) is represented via the exact first-order delta-method variance formula and unbiasedness of the sample-variance estimator numerator under uniform without-replacement sampling.

## Module Overview & Source Correspondence

| Module | Compiled source | Formalized content |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_23810.Preliminaries` | `sections/preliminaries.tex`, `sections/loo.tex` (Sections 2–3) | Ordered SVD & Eckart–Young optimality; generalized Nyström & CUR approximations; Park–Nakatsukasa best-approximation CUR optimality; naive-vs-fast LRO identity & arbitrary CUR LRO underestimation witness |
| `Papers.arxiv_2609_23810.BlindEstimator` | `sections/blindcur_analysis_revision.tex` (Sections 4.1–4.2) | Extra-column sketch matrix & Schur-complement residual; unbiasedness of the squared estimator; bounded-range sub-Gaussian lemma & relative-error sub-Gaussianity; exact without-replacement uniform variance; Jensen & Taylor bias; two-sided and one-sided root-scale tail bounds; joint `4 × 5` witness |
| `Papers.arxiv_2609_23810.WorstCase` | `sections/blindcur_analysis_revision.tex` (Section 4.1, Worst-case) | Yao's minimax principle (exact equality via von Neumann & measure-theoretic transfer); block-diagonal CUR residual family; impossibility of `< (2π - 1)|𝒯|` adaptive column queries & `Ω(d)` lower bound; joint `pinvCurApprox` witness |
| `Papers.arxiv_2609_23810.UncertaintyQuantification` | `sections/blindcur_analysis_revision.tex` (Sections 5.1–5.2) | Delta-method variance, unbiased Horvitz–Thompson sample-variance numerator, and symmetric Gaussian intervals; nonparametric bootstrap moments, Rao–Wu finite-population scaling, Algorithm 1 empirical quantiles & intervals, and joint `4 × 5` witness |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2609_23810'
```
