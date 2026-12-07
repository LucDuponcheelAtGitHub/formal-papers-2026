# Borel Selection of Dominating Hyperplanes (`arXiv:2603.19973v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of *Borel selection of dominating hyperplanes* by Eugenio
Clerico (`arXiv:2603.19973v2`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Borel selection of dominating hyperplanes*
- **Author(s)**: Eugenio Clerico (Department of Statistics, University of Oxford)
- **Copyright**: Copyright © 2026 Eugenio Clerico, retained under CC BY 4.0
- **Source**: https://arxiv.org/abs/2603.19973 (`arXiv:2603.19973v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind
  (see Section 5 of CC BY 4.0, https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2603_19973/` (and
  `Papers/arxiv_2603_19973.lean`), together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint `arXiv:2603.19973v2` by translating
  the mathematical definitions, statements, remarks, and proofs into Lean 4. No endorsement by or
  affiliation with the original author is implied.

## Mathematical Scope

Every theorem, lemma, corollary, multifunction formulation, and technical remark in
`arXiv:2603.19973v2` is formalized completely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external axiomatized
pillars or unproven conjectures:

- **Descriptive-set-theoretic & semi-analytic foundations**
  (`PaperLib.MeasureTheory.Semianalytic`):
  - Novikov's generalized countable separation theorem (Kechris, *Classical Descriptive Set Theory*,
    Theorem 28.5) on Hausdorff topological spaces with measurable open sets and on standard Borel
    spaces.
  - Intrinsic projection-analytic (`MeasureTheory.IsBorelAnalytic`) and coanalytic
    (`MeasureTheory.IsBorelCoanalytic`) subsets of measurable and standard Borel spaces, their
    equivalence with Polish continuous-image analytic sets, Lusin's separation theorem, and
    Souslin's theorem.
  - Upper and lower semi-analytic functions (`MeasureTheory.UpperSemianalytic`,
    `MeasureTheory.LowerSemianalytic`) and ambient subdomain extensions
    (`MeasureTheory.UpperSemianalyticSubdomain`), equivalence of strict and non-strict thresholds,
    Souslin's function measurability criterion, algebraic/lattice/piecewise closure, and parametric
    supremum/infimum preservation over analytic domains.
- **Analytic sandwich & Novikov majoration** (`Papers.arxiv_2603_19973.AnalyticSandwich`):
  - **Lemma 1**: Borel interpolation `u ≤ f ≤ l` between a real-valued upper
    semi-analytic map `u` and lower semi-analytic map `l` on any standard Borel space
    (`Papers.arxiv_2603_19973.exists_measurable_between_of_upperSemianalytic_of_lowerSemianalytic`),
    its `EReal` ($[-\infty, \infty]$) extension, and the `u = l` Souslin specialization.
  - **Lemma 2**: real-valued Borel majoration of any real-valued upper
    semi-analytic map (`Papers.arxiv_2603_19973.exists_measurable_ge_of_upperSemianalytic`),
    together with the extended real-interpolator sandwich between $[-\infty, \infty)$-valued upper
    semi-analytic and $(-\infty, \infty]$-valued lower semi-analytic functions.
- **Dominating-hyperplane selection** (`Papers.arxiv_2603_19973.HyperplaneSelection`):
  - Dominating-hyperplane multifunction `Papers.arxiv_2603_19973.dominatingHyperplanes`
    (Equation (1)) on `EuclideanSpace ℝ (Fin n) × ℝ` and its meager ray-fiber benchmark
    $S(x) = \{\alpha\} \times [0, \infty)$.
  - **Theorem 1**: Borel measurable affine domination $(B(x), C(x))$ on any Borel
    subset $Y \subseteq \mathbb{R}^n$
    (`Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalytic`) and its
    equivalent multifunction Borel selector formulation
    (`Papers.arxiv_2603_19973.exists_everywhereMeasurableSelection_dominatingHyperplanes`).
  - **Corollary 1**: Borel affine hyperplane selection under extended upper
    semi-analyticity on arbitrary/analytic subdomains $Y \subseteq \mathbb{R}^n$
    (`Papers.arxiv_2603_19973.exists_measurable_affine_dom_of_upperSemianalyticSubdomain`,
    generalizing by omitting a separate analyticity binder on $Y$, since
    `UpperSemianalyticSubdomain Y f` automatically implies `AnalyticSet Y` whenever the parameter
    space is nonempty).
- **Linear functional & feature selection** (`Papers.arxiv_2603_19973.LinearSelection`):
  - **Corollary 2** and its analytic-subdomain extension: Borel measurable linear
    functional domination (`Papers.arxiv_2603_19973.exists_measurable_linear_dom_of_upperSemianalytic`,
    `Papers.arxiv_2603_19973.exists_measurable_linear_dom_of_upperSemianalyticSubdomain`) via
    positive conic envelopes.
  - **Corollary 3**: Borel measurable linear selection composed with a Borel feature
    map $\varphi : \mathcal{Y} \to \mathbb{R}^n$ between standard Borel spaces
    (`Papers.arxiv_2603_19973.exists_measurable_feature_dom_of_upperSemianalytic`), plus recovery
    of affine hyperplane selection via $\varphi(y) = (y, 1)$.
- **Subgradient selection** (`Papers.arxiv_2603_19973.SubgradientSelection`):
  - **Corollary 4** and the shifted Borel base-point extension: Borel measurable
    selection of Fenchel–Moreau subgradients (`TauCeti.subdifferential`) for parameter-dependent
    lower semi-analytic functions on `EuclideanSpace ℝ (Fin n)` at $0$
    (`Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_zero_of_lowerSemianalytic`,
    generalizing beyond sectionwise convex functions because `TauCeti.subdifferential` requires no
    convexity hypothesis) and along Borel sections $y_0 : \mathcal{X} \to \mathbb{R}^n$
    (`Papers.arxiv_2603_19973.exists_measurable_mem_subdifferential_of_lowerSemianalytic`),
    accompanied by multi-dimensional coanalytic Euclidean cone witnesses on $\mathbb{R} \times
    \mathbb{R}^2$.

## Section-to-Module Mapping

| Source Section (`papero.tex`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| Section 1 (Introduction) & Section 4 (Hyperplane selection) | `Papers/arxiv_2603_19973/HyperplaneSelection.lean` | `dominatingHyperplanes` (Equation (1)), Theorem 1, Corollary 1 |
| Section 2 (Preliminaries) | `PaperLib/MeasureTheory/Semianalytic/NovikovSeparation.lean`, `PaperLib/MeasureTheory/Semianalytic/Basic.lean` | `IsBorelAnalytic`, `IsBorelCoanalytic`, Lusin/Souslin/Novikov separation, `UpperSemianalytic`, `LowerSemianalytic` |
| Section 3 (Analytic sandwich lemma) | `Papers/arxiv_2603_19973/AnalyticSandwich.lean` | Lemma 1, Lemma 2, extended-real sandwich remarks |
| Section 5 (Linear functional selection) | `Papers/arxiv_2603_19973/LinearSelection.lean` | Corollary 2, subdomain extension, Corollary 3 |
| Section 6 (Subgradient selection) | `Papers/arxiv_2603_19973/SubgradientSelection.lean` | Corollary 4, shifted base-point subgradient selection, 2D witnesses |
| Umbrella re-export | `Papers/arxiv_2603_19973.lean` | Re-exports all paper modules |
