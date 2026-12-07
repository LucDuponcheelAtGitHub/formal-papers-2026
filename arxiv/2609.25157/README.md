# Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Reza Nikandish, *"Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals"* (`arXiv:2609.25157`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ideal Structures in Idealizations and Cardinalities of Annihilating Ideals*
- **Author(s)**: Reza Nikandish
- **Copyright**: Copyright © 2026 Reza Nikandish (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25157 (`arXiv:2609.25157v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For a commutative unital ring $R$, let $\mathcal{I}^*(R) = \{I \lhd R : 0 \neq I \neq R\}$ denote the family of nonzero proper ideals of $R$, and let $\mathcal{A}^*(R) = \{I \in \mathcal{I}^*(R) : \mathrm{Ann}_R(I) \neq 0\}$ denote the subfamily of nonzero proper ideals having nonzero annihilator (the vertex set of the annihilating-ideal graph of $R$). Behboodi and Rakeei (2011, Conjecture 1.5) conjectured that $|\mathcal{A}^*(R)| = |\mathcal{I}^*(R)|$ whenever $R$ is a commutative unital ring that is not an integral domain.

This formalization covers all definitions, lemmas, propositions, theorems, remarks, and structural arguments of `arXiv:2609.25157` unconditionally under standard Lean axioms:

1. **General Ideal Parametrization (`IdealClassification.lean`)**:
   - Models idealizations via Mathlib's `TrivSqZeroExt D M` ($D \ltimes M$) and establishes that $0 \ltimes M = \mathrm{kerIdeal}\,D\,M$ is a square-zero ideal.
   - Proves the full classification of arbitrary ideals $J \lhd (D \ltimes M)$ in terms of triples $(I, N, \varphi)$ where $I = \pi(J) \lhd D$, $N = \{m \in M : (0, m) \in J\} \le_D M$ satisfies $IM \subseteq N$, and $\varphi \in \mathrm{Hom}_D(I, M/N)$ represents $J$ via $J = \{(d, m) : d \in I,\; m + N = \varphi(d)\}$.
   - Specializes $\varphi = 0$ to homogeneous split ideals $I \ltimes N$ (`TrivSqZeroExt.prodIdeal`) and proves left-multiplication closure is equivalent to $IM \subseteq N$.
   - Proves that when $D$ is an integral domain and $M$ is a torsion-free $D$-module, any ideal $J$ with $\pi(J) \neq 0$ has $\mathrm{Ann}_{D \ltimes M}(J) = 0$, so $\mathcal{A}^*(D \ltimes M) = \{0 \ltimes N : 0 \neq N \le_D M\}$, yielding the general cardinality criterion $|\mathrm{Hom}_D(I, M/N)| > |\{0 \neq N' \le_D M\}| \implies |\mathcal{A}^*(D \ltimes M)| < |\mathcal{I}^*(D \ltimes M)|$.

2. **Real Formal Power Series Counterexample (`PowerSeriesExample.lean`)**:
   - Uses the discrete valuation ring structure of $D = \mathbb{R}[[X]]$ (`PowerSeries ℝ`), showing that every nonzero ideal has the form $(X^n)$ ($n \in \mathbb{N}$), so $|\mathrm{Id}(D)| = \aleph_0$, while $D / (X^s) \simeq_{\mathbb{R}} \mathbb{R}^s$ has cardinality $2^{\aleph_0}$ for all $s > 0$ and $|D| = 2^{\aleph_0}$.
   - Proves $\mathcal{A}^*(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]]) = \{0 \ltimes (X^n) : n \in \mathbb{N}\}$ and $|\mathcal{A}^*(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])| = \aleph_0$.
   - Constructs the continuum family $\{J_\varphi : \varphi \in \mathrm{Hom}_D((X), D/(X))\}$ via $\mathrm{Hom}_D((X), D/(X)) \simeq_{\mathbb{R}} \mathbb{R}$ to establish $2^{\aleph_0} \le |\mathcal{I}^*(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])|$, and bounds all homomorphism fibers across the countably many admissible pairs $I \le N$ to obtain $|\mathrm{Id}(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])| \le \aleph_0 \cdot 2^{\aleph_0} = 2^{\aleph_0}$.
   - Concludes $|\mathcal{A}^*(R)| = \aleph_0 < 2^{\aleph_0} = |\mathcal{I}^*(R)|$ for $R = \mathbb{R}[[X]] \ltimes \mathbb{R}[[X]]$, refuting `CommRing.BehboodiRakeeiConjecture` in every universe.

3. **General DVR Criterion and Direct-Product Indecomposability (`Indecomposability.lean`)**:
   - Generalizes the cardinality separation and refutation of `CommRing.BehboodiRakeeiProperty` to $D \ltimes D$ for any discrete valuation ring $D$ with uncountable residue field ($\aleph_0 < |D/\mathfrak{m}_D|$).
   - Proves that the only idempotents of $\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]]$ are $(0,0)$ and $(1,0)$, and hence $\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]]$ admits no nontrivial direct product decomposition $A \times B$.

## Section-to-Module Mapping

| Paper Section / Label | Mathematical Content | Lean Module (`Papers.arxiv_2609_25157.*`) | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 1 | Families $\mathcal{I}^*(R)$, $\mathcal{A}^*(R)$, annihilating-ideal graph, Behboodi–Rakeei Conjecture | `CommRing` (re-exported via `IdealClassification`) | `CommRing.nonzeroProperIdeals`, `CommRing.annihilatingNonzeroProperIdeals`, `CommRing.annihilatingIdealGraph`, `CommRing.BehboodiRakeeiConjecture` |
| Section 2 (intro) | Square-zero augmentation ideal $0 \ltimes M$ | `IdealClassification` | `kerIdeal_eq_set`, `kerIdeal_eq_set_inr`, `kerIdeal_sq_zero` |
| Section 2, `\label{thm:classification}` | Triple parametrization $(I, N, \varphi)$ and bijection with ideals of $D \ltimes M$ | `IdealClassification` | `ideal_existsUnique_graphHom`, `graphIdeal_spec`, `idealTripleEquiv`, `ideal_classification` |
| Section 2, `\label{rem:literature}` | Homogeneous ideals $I \ltimes N$, closure criterion $IM \subseteq N$, $\varphi = 0$ case | `IdealClassification` | `homogeneous_subset_ideal_iff`, `graphIdeal_zero_eq_homogeneous` |
| Section 2, `\label{prop:ann}` | Vanishing annihilator for $\pi(J) \neq 0$ and $\mathcal{A}^*(D \ltimes M) = \{0 \ltimes N : N \neq 0\}$ | `IdealClassification` | `annihilator_eq_zero_of_projIdeal_ne_bot`, `annihilatingNonzeroProperIdeals_eq`, `annihilatingNonzeroProperIdeals_eq_prodIdeal` |
| Section 2, `\label{prop:criterion}` | General cardinality separation criterion for $D \ltimes M$ | `IdealClassification` | `card_annihilating_lt_card_nonzeroProperIdeals`, `card_annihilating_lt_card_nonzeroProperIdeals'` |
| Section 3, `\label{lem:quotients}` | Ideals of $\mathbb{R}[[X]]$, $\mathbb{R}[[X]] / (X^s) \simeq_{\mathbb{R}} \mathbb{R}^s$, continuum cardinalities | `PowerSeriesExample` | `realPowerSeries_nonzeroIdeal_eq_span_X_pow`, `realPowerSeriesQuotientSpanXPowEquiv`, `card_realPowerSeries_quotient_span_X_pow`, `card_realPowerSeries`, `lemma_quotients` |
| Section 3.1, `\label{prop:ann-example}` | Classification and $\aleph_0$ cardinality of $\mathcal{A}^*(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])$ | `PowerSeriesExample` | `annihilatingNonzeroProperIdeals_realPowerSeries_tsze`, `card_annihilatingNonzeroProperIdeals_realPowerSeries_tsze` |
| Section 3.2 | Continuum lower bound $2^{\aleph_0} \le |\mathcal{I}^*(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])|$ | `PowerSeriesExample` | `homSpanXQuotientSpanXEquivReal`, `card_hom_spanX_quotient_spanX`, `continuum_le_card_nonzeroProperIdeals_realPowerSeries_tsze` |
| Section 3.3 | Fiber bounds and continuum upper bound $|\mathrm{Id}(\mathbb{R}[[X]] \ltimes \mathbb{R}[[X]])| \le 2^{\aleph_0}$ | `PowerSeriesExample` | `card_hom_ideal_quotient_le_continuum`, `card_ideal_realPowerSeries_tsze_le_continuum`, `card_nonzeroProperIdeals_realPowerSeries_tsze_le_continuum` |
| Section 3.3, `\label{thm:main}` | Exact cardinals $|\mathcal{A}^*(R)| = \aleph_0 < 2^{\aleph_0} = |\mathcal{I}^*(R)|$ and conjecture refutation | `PowerSeriesExample` | `card_nonzeroProperIdeals_realPowerSeries_tsze`, `card_annihilating_lt_card_nonzeroProperIdeals_realPowerSeries_tsze`, `main_theorem`, `not_behboodiRakeeiConjecture` |
| Section 4 | General DVR criterion, idempotent rigidity, and direct-product indecomposability | `Indecomposability` | `dvr_uncountable_residue_idealization_separation`, `realPowerSeries_tsze_isIdempotentElem_iff`, `realPowerSeries_tsze_indecomposable`, `exists_indecomposable_nonDomain_not_behboodiRakeeiProperty` |
