# Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type Distribution Classes (`arXiv:2605.15395`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Oscar Peralta, *Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type Distribution Classes* (`arXiv:2605.15395`, submitted 2026-05-14), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Equivalence and Separation for Multivariate Matrix-Exponential and Phase-Type Distribution Classes*
- **Author(s)**: Oscar Peralta
- **Copyright**: Copyright © 2026 Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15395v1 (`arXiv:2605.15395v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

Every compiled definition, remark, lemma, theorem, and corollary in `MVME_MVPH_Final.tex` is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Definitions & Preliminary Inclusions (Section 2)**:
   - Univariate matrix-exponential ($\mathrm{ME}$) and phase-type ($\mathrm{PH}$) classes, transient Markov subgenerator M-matrix/Hurwitz equivalences, and rational Laplace--Stieltjes characterizations (`Definition 2.1`).
   - Kulkarni reward-based classes $\mathrm{MPH}^*_n$, $\mathrm{MME}^*_n$, and normalized $\mathrm{MME}^*_n$ (`Definition 2.2`, `Remark 2.3`), Bladt--Nielsen projection-based classes $\mathrm{MVME}_n$ and $\mathrm{MVPH}_n$ (`Definition 2.4`), and preliminary inclusions $\mathrm{MPH}^*_n \subseteq \mathrm{MVPH}_n$ and $\mathrm{MME}^*_n \subseteq \mathrm{MVME}_n$ (`Remark 2.5`).
2. **Equivalence of $\mathrm{MVME}_n$ and $\mathrm{MME}^*_n$ (Section 3)**:
   - Bladt--Nielsen equivalence between all positive projections lying in $\mathrm{ME}$ and proper rationality of the joint Laplace transform (`Definition 2.4`).
   - Multivariable constant-input state-space realization (`Theorem 3.1`), realification (`Remark 3.2`), closing-column normalization to $\mathbf{1}_N$ (`Lemma 3.3`), block-diagonalization of the resolvent (`Lemma 3.4`), Hurwitz-stable $2q \times 2q$ augmentation (`Lemma 3.5`), and equality $\mathrm{MVME}_n = \mathrm{MME}^*_n$ via normalized Kulkarni representations (`Theorem 3.6`).
3. **Strict Separation of $\mathrm{MPH}^*_n$ and $\mathrm{MVPH}_n$ for $n \ge 3$ (Section 4)**:
   - Multiplicativity of leading homogeneous parts (`Lemma 4.1`) and minimal-denominator leading linear factorization for $\mathrm{MPH}^*_n$ (`Theorem 4.2`).
   - Explicit density and quadratic-cone support geometry of the trivariate $\mathcal{W}_2(2, \tfrac{1}{2}\mathbf{I}_2)$ Wishart trace vector $\bm{X}$ (`Lemma 4.3`, `Remark 4.4`), non-membership $\bm{X} \notin \mathrm{MPH}^*_3$ (`Theorem 4.5`), membership $\bm{X} \in \mathrm{MVPH}_3$ (`Theorem 4.6`), and strict separation $\mathrm{MPH}^*_n \subsetneq \mathrm{MVPH}_n$ for all $n \ge 3$ (`Corollary 4.7`).

## Module Map

- `Papers/arxiv-2605.15395.lean` — Top-level umbrella importing all modules of the formalization.
- `Papers/arxiv-2605.15395/Definitions.lean` — Nonnegative orthant, Laplace transforms, subgenerator equivalences, and univariate $\mathrm{ME}$ (`Definition 2.1`).
- `Papers/arxiv-2605.15395/UnivariateTransforms.lean` — Rational characterization of $\mathrm{ME}$ and closure laws for $\mathrm{PH}$ (`Definition 2.1`).
- `Papers/arxiv-2605.15395/MultivariateClasses.lean` — Definitions and preliminary inclusions for $\mathrm{MPH}^*_n$, $\mathrm{MME}^*_n$, $\mathrm{MVME}_n$, and $\mathrm{MVPH}_n$ (`Definitions 2.2, 2.4`, `Remarks 2.3, 2.5`).
- `Papers/arxiv-2605.15395/RationalRealization.lean` — Multivariable state-space realization, realification, and closing-column normalization (`Theorem 3.1`, `Remark 3.2`, `Lemma 3.3`).
- `Papers/arxiv-2605.15395/KulkarniAugmentation.lean` — Block-diagonal resolvent and Hurwitz-stable state-space augmentation (`Lemmas 3.4, 3.5`).
- `Papers/arxiv-2605.15395/BladtNielsenRationality.lean` — Exponential moments and Hankel determinant polynomials for Bladt--Nielsen rationality (`Definition 2.4`).
- `Papers/arxiv-2605.15395/RationalRayExtension.lean` — Polynomial recurrence extraction along rays and complex analytic continuation (`Definition 2.4`).
- `Papers/arxiv-2605.15395/CoprimeRationalReduction.lean` — UFD coprime reduction, resultant origin pole exclusion, and Bladt--Nielsen rationality equivalence (`Definition 2.4`).
- `Papers/arxiv-2605.15395/MVMEEquivalence.lean` — Constructive normalized $\mathrm{MME}^*_n$ realization and $\mathrm{MVME}_n = \mathrm{MME}^*_n$ (`Theorem 3.6`).
- `Papers/arxiv-2605.15395/LeadingFactorization.lean` — Leading homogeneous parts (`Lemma 4.1`), Kulkarni determinant leading factorization, Wishart matrices, quadratic non-factorization, and cone geometry.
- `Papers/arxiv-2605.15395/WishartDensity.lean` — Wishart trace density (`Lemma 4.3`), support cone (`Remark 4.4`), and determinant-form Laplace transform.
- `Papers/arxiv-2605.15395/Separation.lean` — Minimal-denominator leading factorization (`Theorem 4.2`), Wishart separation in dimension $3$ (`Theorems 4.5, 4.6`), and $\mathrm{MPH}^*_n \subsetneq \mathrm{MVPH}_n$ for $n \ge 3$ (`Corollary 4.7`).
- `## Formalization Notes` — Formalization notes summary (`None.`).
