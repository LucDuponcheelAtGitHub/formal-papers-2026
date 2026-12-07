# Countable Compactness and Free Abelian Topological Groups (`arXiv:2610.12131v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Countable Compactness and Free Abelian Topological Groups (arXiv metadata title: *Countable compactness is $A$-invariant*)
- **Author**: Zhouxiang Huang (Institute of Mathematics, Nanjing Normal University)
- **Copyright**: Copyright © 2026 Zhouxiang Huang, retained under the license below.
- **Source**: https://arxiv.org/abs/2610.12131 (`arXiv:2610.12131v1`, dated September 8, 2026; submitted October 8, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or conditions of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_12131/`, `Papers/arxiv_2610_12131.lean`, and the accompanying `README.md` files are an AI-generated formalization adapted from `arXiv:2610.12131v1`, translating its definitions, lemmas, propositions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

This directory contains a complete, `sorry`-free formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms or imported megatheorems) of all definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2610.12131v1` (`countably_compact.tex`).

Let $F(X)$ (`MarkovFreeTopologicalGroup X`) and $A(X)$ (`FreeAbelianTopologicalGroup X`) denote the Markov free topological group and the free Abelian topological group over a Tychonoff (`T35Space`) space $X$. Spaces $X$ and $Y$ are called $M$-equivalent (`TopologicalSpace.MarkovEquivalent`) if $F(X) \simeq_{\mathrm{t}*} F(Y)$ and $A$-equivalent (`TopologicalSpace.AbelianEquivalent`) if $A(X) \simeq_{\mathrm{t}+} A(Y)$. The main result proves that if $X$ and $Y$ are Tychonoff spaces and $A(X) \simeq_{\mathrm{t}+} A(Y)$, then $X$ is countably compact (`CountablyCompactSpace`) if and only if $Y$ is countably compact; consequently, countable compactness is both an $A$-invariant and an $M$-invariant, resolving Open Problem 7.10.1 of Arhangel'skiĭ and Tkachenko.

All four cited preliminary facts on free topological groups in Proposition 2.1—descent of $M$-equivalence to $A$-equivalence, $A$-invariance of pseudocompactness, bounded word-length containment $P \subseteq A_n(S)$ of pseudocompact subsets $P \subseteq A(S)$, and the topological embedding $A(S) \hookrightarrow A(\beta S)$ for pseudocompact Tychonoff $S$—together with compactness of $A_n(K)$ for compact $K$ are proved unconditionally under standard Lean axioms in `PaperLib/Topology/Algebra/Group/FreeAbelianFiltration.lean`.

## Section-to-Module Mapping

| Source Section & Item (`arXiv:2610.12131v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1.2 | `Papers/arxiv_2610_12131/CountableCompactInvariance.lean` | `TopologicalSpace.countablyCompactSpace_abelian_and_markov_invariant` |
| Section 2, Word length $\ell_X(g)$, $A_n(X)$, Proposition 2.1, compactness of $A_n(K)$ | `PaperLib/Topology/Algebra/Group/FreeAbelianFiltration.lean` | `FreeAbelianTopologicalGroup.wordLength`, `FreeAbelianTopologicalGroup.wordLengthBall`, `FreeAbelianTopologicalGroup.isCompact_wordLengthBall`, `MarkovFreeTopologicalGroup.abelianizeCongr`, `TopologicalSpace.MarkovEquivalent.abelianEquivalent`, `FreeAbelianTopologicalGroup.isPseudocompact_iff_of_equiv`, `FreeAbelianTopologicalGroup.exists_subset_wordLengthBall_of_isPseudocompact`, `FreeAbelianTopologicalGroup.isEmbedding_map_stoneCechUnit` |
| Section 2, Definition 2.2 | `Papers/arxiv_2610_12131/CountableCompactInvariance.lean` | `TopologicalSpace.IsTopologicalFreeAbelianBasis`, `TopologicalSpace.IsTopologicalFreeAbelianBasis.equiv`, `TopologicalSpace.IsTopologicalFreeAbelianBasis.coord` |
| Section 3, $\omega^*$, $D^*$, Lemmas 3.1--3.6 | `Papers/arxiv_2610_12131/UltrafilterLimits.lean` | `TopologicalSpace.omegaStar`, `TopologicalSpace.omegaStarTrace`, `TopologicalSpace.wallmanHomeomorphStoneCech_mem_closure_iff`, `TopologicalSpace.singleton_stoneCechExtend_wallmanHomeomorphStoneCech_eq_biInter`, `TopologicalSpace.gammaOmegaStar`, `TopologicalSpace.dense_gammaOmegaStar`, `TopologicalSpace.bairePartitionPiece`, `TopologicalSpace.exists_isOpen_nonempty_subset_bairePartitionPiece`, `TopologicalSpace.IsUltrafilterLimStoneCech`, `TopologicalSpace.existsUnique_isUltrafilterLimStoneCech`, `TopologicalSpace.omegaStarLim`, `TopologicalSpace.continuous_omegaStarLim`, `TopologicalSpace.isClosed_omegaStarLim_eq` |
| Section 3, Theorem 3.7, Lemma 3.8, Theorem 3.9, Corollary 3.10 | `Papers/arxiv_2610_12131/CountableCompactInvariance.lean` | `TopologicalSpace.isCountablyCompact_of_closure_eq_of_isTopologicalFreeAbelianBasis`, `FreeAbelianTopologicalGroup.stoneCechLiftEquiv`, `FreeAbelianTopologicalGroup.existsUnique_stoneCech_equiv_comp_map`, `FreeAbelianTopologicalGroup.exists_stoneCech_equiv_restrict_range`, `FreeAbelianTopologicalGroup.countablyCompactSpace_iff_of_equiv`, `TopologicalSpace.AbelianEquivalent.countablyCompactSpace_iff`, `MarkovFreeTopologicalGroup.countablyCompactSpace_iff_of_equiv`, `TopologicalSpace.MarkovEquivalent.countablyCompactSpace_iff` |

## Verification

Build and audit the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2610_12131'
```
