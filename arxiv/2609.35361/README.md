# Disproof of the Dominating Hadwiger Conjecture (`arXiv:2609.35361`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Freddie Illingworth and Raphael Steiner, *"Disproof of the dominating Hadwiger conjecture"* (`arXiv:2609.35361`), completed strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *Disproof of the dominating Hadwiger conjecture*
- **Author(s)**: Freddie Illingworth, Raphael Steiner
- **Copyright**: Copyright © 2026 Freddie Illingworth, Raphael Steiner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.35361 (`arXiv:2609.35361v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes every mathematical definition, lemma, theorem, corollary, and spectral remark in the compiled source `main.tex` (`arXiv:2609.35361`), including:
  - Dominating $K_t$-models (`con:dom`) and the implication `DominatingHadwigerConjecture → SimpleGraph.HadwigerConjecture` on the canonical `PaperLib.Combinatorics.GraphImmersion.Conjectures.SimpleGraph.HadwigerConjecture` carrier.
  - Complete construction of the Suzuki--Tits graph $\mathrm{ST}_q$ over $\mathbb{F}_q^4$ ($q = 2^{2h+1}$) using `TauCeti.Suzuki` generators, together with vertex-, arc-, and co-arc-transitivity and all parts `(a)`–`(g)` of `lem:suzukitits`.
  - Strong regularity (`SimpleGraph.IsSRGWith`), exact adjacency eigenvalues and multiplicities (`SimpleGraph.HasThreeEigenvalues`, `SimpleGraph.eigenvalueMultiplicity`), and $(n, d, \lambda)$-spectral expansion (`SimpleGraph.IsSpectralExpander`) of $\mathrm{ST}_q$ (Remark 2.2).
  - Bivariate root counting over $\mathbb{F}_q$ on `(t, σ(t))` (`lem:poly`) proved via `PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection`.
  - The polynomial-method line-filling lemma (`lem:line-filling`) via `MvPolynomial.schwartz_zippel_totalDegree`.
  - Existence of the pseudorandom triangle-free spanning subgraph $H_0 \subseteq \mathrm{ST}_q$ (`lem:random`) proved combinatorially with rational Chernoff bounds.
  - Main Theorem (`thm:main`), disproof of the dominating Hadwiger conjecture (`¬ DominatingHadwigerConjecture`), and the Footnote 1 universal-vertex linear chromatic-gap corollary.

## Module-to-Source Correspondence

| Module | Paper Section(s) / Label(s) | Main Formalized Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_35361.Models` | §1 (`con:dom`), Footnote 1 helpers | `IsCliqueModel`, `IsDominatingCliqueModel`, `HasDominatingCliqueModel`, `DominatingHadwigerConjecture`, `DominatingHadwigerConjecture.hadwigerConjecture`, `addUniversalVertices`, `not_hasDominatingCliqueModel_addUniversalVertices`, `le_chromaticNumber_addUniversalVertices` |
| `Papers.arxiv_2609_35361.TitsPolynomial` | Appendix A (`lem:poly`, `lem:suzukitits` preliminaries) | `titsAutomorphism`, `titsStar`, `natCard_roots_tits_pair_le`, `card_roots_tits_pair_le`, `exists_gcd_factorization_mvPolynomial` |
| `Papers.arxiv_2609_35361.SuzukiTitsGraph` | §2 (`lem:suzukitits` `(a)`–`(d)`, transitivity) & Appendix A | `suzukiTitsDirections`, `suzukiTitsGraph`, `suzukiTitsCliques`, `vertexTransitive_suzukiTitsGraph`, `arcTransitive_suzukiTitsGraph`, `coArcTransitive_suzukiTitsGraph`, `card_suzukiTitsCliques`, `degree_suzukiTitsGraph`, `exists_clique_of_isNClique_three` |
| `Papers.arxiv_2609_35361.LineFilling` | §2 (`lem:line-filling`) | `boundedDegExponents`, `polySpaceLe`, `card_le_of_lineFilling` |
| `Papers.arxiv_2609_35361.SuzukiTitsQuadForm` | §2 (`lem:suzukitits` `(e)`) & Appendix A (`claim:Q`, `claim:pst`, `claim:ABC`) | `suzukiTitsQuadForm`, `commonNeighborParam`, `natCard_commonNeighbors_of_not_adj`, `tripPolyA`, `tripPolyB`, `tripPolyC`, `trip_commonNeighbor_equation` |
| `Papers.arxiv_2609_35361.SuzukiTitsNeighborhoods` | §2 (`lem:suzukitits` `(f)`–`(g)`) & Appendix A | `natCard_commonNeighbors_triple_lt`, `exists_finset_card_lt_sq_natCard_commonNeighbors_quad_le`, `suzukiTitsGraph_properties` |
| `Papers.arxiv_2609_35361.SuzukiTitsSpectrum` | §2 (Remark 2.2) | `isSRGWith_suzukiTitsGraph`, `hasThreeEigenvalues_suzukiTitsGraph`, `eigenvalueMultiplicity_suzukiTitsGraph_principal`, `eigenvalueMultiplicity_suzukiTitsGraph_pos`, `eigenvalueMultiplicity_suzukiTitsGraph_neg`, `isSpectralExpander_suzukiTitsGraph`, `suzukiTitsGraph_srg_spectrum_and_expander` |
| `Papers.arxiv_2609_35361.RandomSubgraph` | §3.1 (`lem:random` model & Chernoff bounds) | `ColoringSample`, `randomSubgraph`, `randomSubgraph_cliqueFree_three`, `randomSubgraph_bipartite_on_clique`, `sum_choose_le_chernoff`, `exists_nat_pow_mul_lt` |
| `Papers.arxiv_2609_35361.RandomSubgraphBounds` | §3.1 (`lem:random`) | `exists_triangleFree_subgraph_suzukiTitsGraph` |
| `Papers.arxiv_2609_35361.MainTheorem` | §1 (`thm:main`, Footnote 1) & §3.2 (`sec:complement`) | `exists_graph_not_hasDominatingCliqueModel`, `not_dominatingHadwigerConjecture`, `exists_graph_chromaticNumber_ge_not_hasDominatingCliqueModel` |
| `Papers.arxiv_2609_35361` | Top-level public export | Re-exports all modules of the formalization |
