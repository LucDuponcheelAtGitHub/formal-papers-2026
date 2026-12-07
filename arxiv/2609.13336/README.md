# NOC NOC, Who's There? Clustering Systems of Tree-Child and Normal Networks (`arXiv:2609.13336v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Anna Lindeberg, Marc Hellmuth
- **Title**: *NOC NOC, who's there? Clustering systems of tree-child and normal networks*
- **e-Print**: [`arXiv:2609.13336v1`](https://arxiv.org/abs/2609.13336) (submitted September 11, 2026; revised September 15, 2026)

## Source & Attribution

- **Title**: NOC NOC, who's there? Clustering systems of tree-child and normal networks
- **Authors**: Anna Lindeberg (Department of Mathematics, Stockholm University) and Marc Hellmuth (Theoretical Computer Science Group, Leipzig University)
- **Copyright**: Copyright © 2026 Anna Lindeberg, Marc Hellmuth. Retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2609.13336 (`arXiv:2609.13336v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided under the `CC BY 4.0` license without representations or warranties of any kind, as set forth in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2609.13336.lean` and `Papers/arxiv-2609.13336/*.lean`) and companion documentation (`Papers/arxiv-2609.13336/README.md`) are an AI-generated mathematical formalization adapted from `arXiv:2609.13336v1`, translating the paper's definitions, statements, and proofs into machine-checked Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and corollary in `arXiv:2609.13336v1` is formalized inside `namespace Papers.arxiv_2609_13336` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproved external assumptions. Cited background results used in the paper's proofs — including the visibility equivalence for tree-child networks (Cardona et al., 2009, Lemma 2), the path-comparability condition for tree-child and normal networks (Hellmuth et al., 2023, Corollary 14), the characterization and uniqueness of regular networks via the Hasse diagram $\mathcal{H}(\mathfrak{C})$ (Hellmuth et al., 2023, Proposition 2 and Theorem 2; Hellmuth, Lindeberg, and Moulton, 2026, Theorem 3.14), and the existence and uniqueness of semi-regular phylogenetic separated realizations (Hellmuth et al., 2023, Theorem 6 and Proposition 8) — are proved in full from first principles.

## Section-to-Module Mapping

| Paper section | Lean module(s) | Mathematical contents |
|:--- |:--- |:--- |
| Section 2 (Preliminaries) | `Papers/arxiv-2609.13336/SetSystemDefs.lean`, `Papers/arxiv-2609.13336/Defs.lean`, `Papers/arxiv-2609.13336/Network.lean`, `Papers/arxiv-2609.13336/HasseRealization.lean` | Set systems, clustering systems, set overlap, finite rooted DAG phylogenetic networks `PhylogeneticNetwork X` on `PaperLib.Combinatorics.Digraph.OutForest.Digraph`, reachability order `ReachLe`, shortcuts, tree-child and normal networks, vertex visibility, Theorem 1, clusters $\mathtt{C}_N(v)$ and clustering systems $\mathfrak{C}_N$, leaf-preserving network isomorphisms `PhylogeneticNetwork.Iso`, Hasse diagrams $\mathcal{H}(\mathfrak{C})$, regular networks, PCC, and semi-regularity |
| Section 3 (Inclusion-visibility and the NOC property) | `Papers/arxiv-2609.13336/SetSystemDefs.lean`, `Papers/arxiv-2609.13336/SetSystemBounds.lean`, `Papers/arxiv-2609.13336/HasseRealization.lean` | Definition 1 inclusion-visibility and strict-compatibility equivalence, Lemma 2 relating vertex visibility and cluster inclusion-visibility, Definition 2 not-overlap-covered (NOC) sets and witnesses, Lemma 3 sharp $n(n+1)/2$ cardinality bound and extremal family, and Lemma 4 equivalence of inclusion-visibility and NOC |
| Section 4 (Characterizations and algorithmic consequences) | `Papers/arxiv-2609.13336/HasseRealization.lean`, `Papers/arxiv-2609.13336/Algorithms.lean`, `Papers/arxiv-2609.13336/SeparatedNetwork.lean`, `Papers/arxiv-2609.13336/SeparatedUniqueness.lean`, `Papers/arxiv-2609.13336/Bijection.lean` | Theorem 5 characterizing normal networks via semi-regularity and NOC, Corollary 6 characterizing normal- and tree-child-realizable clustering systems via NOC and $\mathcal{H}(\mathfrak{C})$, Corollary 7 sharp quadratic cluster and vertex bounds, Corollary 8 explicit characteristic-vector NOC recognition in $\le 5 \min\{|\mathfrak{C}|^2 n, n^5\}$ elementary steps and explicit polynomial-time Hasse network construction, canonical separated realizations and uniqueness up to `Iso`, and Corollary 9 bijections between strong-phylogenetic normal networks, phylogenetic separated normal networks, and $\mathsf{NOC}(X)$ |
| Section 5 (Concluding Remarks and Outlook) | `Papers/arxiv-2609.13336/SetSystemDefs.lean`, `Papers/arxiv-2609.13336/SetSystemBounds.lean`, `Papers/arxiv-2609.13336/HasseRealization.lean`, `Papers/arxiv-2609.13336/Bijection.lean` | Enumerative identities for $q_n$ (`nocClusteringSystemCount`) and $q_{n,k}$ (`nocClusteringSystemWithReticulationsCount`), order-theoretic poset visibility (`IsPosetVisible`), hereditary closure of NOC and normal realizability, laminar families and hierarchies as NOC systems, and Proposition 10 proving that inclusion-minimal and minimum set covers satisfy NOC and that inclusion-maximal members form a minimum set cover for any NOC set system |

## Summary of Main Formalized Results

All declarations listed below are in `namespace Papers.arxiv_2609_13336`:

| Paper statement | Lean declaration(s) |
|:--- |:--- |
| Theorem 1 | `PhylogeneticNetwork.isNormal_iff_isShortcutFree_and_forall_isVisible` |
| Definition 1 (Inclusion-visibility) | `IsInclusionVisibleWitness`, `IsInclusionVisible`, `isStrictCompatible_iff_forall_isInclusionVisible` |
| Lemma 2 | `PhylogeneticNetwork.IsVisible.isInclusionVisible_cluster`, `PhylogeneticNetwork.IsSemiRegular.isVisible_iff_isInclusionVisible_cluster` |
| Definition 2 (NOC property) | `overlapUnion`, `IsNOCIn`, `IsNOCWitness`, `HasNOCProperty` |
| Lemma 3 | `card_le_of_hasNOCProperty`, `hasNOCProperty_extremalNOCSystem`, `card_extremalNOCSystem`, `exists_isSetSystem_hasNOCProperty_card_eq`, `exists_isClusteringSystem_hasNOCProperty_card_eq` |
| Lemma 4 | `isInclusionVisible_iff_isNOCIn`, `isInclusionVisibleWitness_iff_isNOCWitness`, `forall_isInclusionVisible_iff_hasNOCProperty` |
| Theorem 5 | `PhylogeneticNetwork.isNormal_iff_isSemiRegular_and_forall_isInclusionVisible`, `PhylogeneticNetwork.isNormal_iff_isSemiRegular_and_hasNOCProperty`, `PhylogeneticNetwork.tfae_isNormal` |
| Corollary 6 | `PhylogeneticNetwork.tfae_clusteringSystem_noc`, `PhylogeneticNetwork.hasNOCProperty_iff_exists_isNormal_realizes`, `PhylogeneticNetwork.hasNOCProperty_iff_exists_isTreeChild_realizes`, `PhylogeneticNetwork.isNormal_hasseNetwork_of_hasNOCProperty` |
| Corollary 7 (Cluster and vertex bounds) | `PhylogeneticNetwork.IsTreeChild.card_clusteringSystem_le`, `PhylogeneticNetwork.IsNormal.card_clusteringSystem_le`, `PhylogeneticNetwork.IsTreeChild.card_vertex_le_of_isRegular`, `PhylogeneticNetwork.IsNormal.card_vertex_le_of_isRegular`, `PhylogeneticNetwork.exists_isNormal_isRegular_card_clusteringSystem_and_vertex_eq` |
| Corollary 8 | `PhylogeneticNetwork.recognizeNOC`, `PhylogeneticNetwork.recognizeNOC_eq_true_iff`, `PhylogeneticNetwork.recognizeNOC_steps_le`, `PhylogeneticNetwork.constructHasseAdj`, `PhylogeneticNetwork.constructHasseAdj_steps_le`, `PhylogeneticNetwork.constructedHasseNetwork`, `PhylogeneticNetwork.recognize_and_construct_normal_network`, `PhylogeneticNetwork.decideHasNOCProperty` |
| Corollary 9 | `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivNOC`, `PhylogeneticNetwork.separatedPhylogeneticNormalIsoClassEquivNOC`, `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivSeparated`, `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassEquivSeparated_spec` |
| Section 5 ($q_n$ and $q_{n,k}$ enumeration) | `PhylogeneticNetwork.card_strongPhylogeneticNormalIsoClass_eq`, `PhylogeneticNetwork.card_separatedPhylogeneticNormalIsoClass_eq`, `PhylogeneticNetwork.strongPhylogeneticNormalIsoClassWithReticulationsEquiv`, `PhylogeneticNetwork.card_strongPhylogeneticNormalIsoClass_with_reticulations_eq` |
| Proposition 10 | `IsInclusionMinimalSetCover.hasNOCProperty`, `IsMinimumSetCover.hasNOCProperty`, `isMinimumSetCover_maximalMembers_of_hasNOCProperty`, `isMinimumSetCover_of_eq_maximalMembers_of_hasNOCProperty` |
