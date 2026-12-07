# The Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ICALP.2026.169`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Complexity of Finding Coset-Generating Polymorphisms and the Promise Metaproblem*
- **Author(s)**: Manuel Bodirsky, Armin Weiß
- **Copyright**: Copyright © Manuel Bodirsky, Armin Weiß (retained under CC BY 4.0).
- **Source**: `lipics-icalp-2026-169`; DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.169; LIPIcs ICALP 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the results of the paper in Lean 4 under `namespace Papers.lipics_icalp_2026_169`, building on the polynomial-time and NP-completeness Turing machine complexity framework from `CslibFrontier`, relation-preservation predicates from `Cslib.Logic.IsPolymorphism`, and group-theoretic / modular arithmetic foundations from `Mathlib`. All theorems are proved unconditionally under standard Lean axioms.

## Formalized Results & Module Structure

- **`Structures.lean`**: Explicit list-encoded finite relational structures (`RelStructure`, `encRelStructure`), well-formedness, signatures, homomorphisms, powers, endomorphisms, cores, polymorphisms, function clones (`Clone`), and the basic implication that Maltsev polymorphisms yield Siggers polymorphisms (`RelStructure.has_siggers_of_has_maltsev`).
- **`GroupCosets.lean`**: Dihedral group order-2 coset characterizations (`lemma17_dihedral_orderTwoCosets`, `lemma17_dihedral_orderTwoCosets_pair`, `remark18_dihedral_odd_orderTwoCosets`), Sylow-based classification of groups of order $4p$ for primes $p \ge 5$ (`order_four_mul_prime_classification`), graph decomposition of order-2 coset graphs (`matchingBipartite_of_orderTwoCoset_graph`), and polynomial-time prime search above $n / 2$ (`computableInPolyTime_findPrimeGe5`).
- **`Identities.lean`**: Function signatures (`FnSig`), terms, linear and height-one identities, identity entailment (`Entails`, `EntailsEq`), triviality, and consistency:
  - **Lemma 2** (`lemma2_extendClone`): Extending clones to one additional element while preserving linear identities not entailing $x \approx y$.
  - **Lemma 3** (`lemma3_idempotent_linear_consistent_iff`, `lemma3_heightOne_consistent_iff`): Consistency characterizations for idempotent linear identities and height-one identities.
  - **Lemma 9** (`lemma9_coset_iff`, `lemma9_empty_counterexample`): Coset characterization of relations preserved by $x y^{-1} z$.
  - **Lemma 10** (`lemma10_cosetGenerating_iff_heap`, `lemma10_empty_counterexample`, `RelStructure.isCosetStructure_iff_satisfies_sigmaHeap`): Equivalence of coset-generating operations and heap operations.
  - **Proposition 12** (`prop12_coset_not_linear_definable`): Coset structures cannot be defined by any set of linear identities.
- **`Indicator.lean`**: Polynomial-time domain-element expansions (`expandStruct`) and indicator structures with pinned variables (`indicatorWithPins`), together with the homomorphism-witness correspondence (`homomorphism_indicatorWithPins_of_ids`).
- **`PromiseMeta.lean`**: Complexity-theoretic definitions of `Meta`, `PMeta`, `PCMetaInP`, `UniformCSP`, `UniformCSPInP`, and `SemiuniformCSPInP`, **Observation 5** (`observation5_pmeta_of_pcmeta`), and NP membership for finite identity sets (`meta_mem_NP`).
- **`PromiseCSP.lean`**: Self-reduction witness reconstruction (`opWitness_of_indicatorWithPins_hom`), **Proposition 7** (`proposition7_pcmeta_in_P`, `proposition7_pmeta_in_P`), and **Proposition 8** (`proposition8_uniform_of_pcmeta_semiuniform`).
- **`PromiseMetaHard.lean`**: Reduction from 3-colorability to strong Maltsev / height-one metaproblems proving **Proposition 6** (`proposition6_pmeta_npHard`) and **Theorem 4** (`theorem4_meta_npComplete`).
- **`MatchingBipartite.lean`**: NP-completeness of partitioning edges of a finite simple graph into a matching and a bipartite graph (**Lemma 16 / Lemma 20**: `matchingBipartite_npHard`, `matchingBipartite_npComplete`) via positive NAE-3SAT, plus polynomial-time star-vertex normalization (`computableInPolyTime_normWithStar`).
- **`CosetMetaproblem.lean`**: Logspace/polynomial-time reduction from `MatchingBipartite` to `Meta sigmaHeap`, proving:
  - **Theorem 1 / Theorem 13** (`theorem13_meta_sigmaHeap_npHard`, `theorem13_meta_sigmaHeap_npComplete`, `cosetStructure_npComplete`).
  - **Corollary 14** (`corollary14_matchingBipartite_in_P_of_pcmeta_sigmaHeap`, `corollary14_P_eq_NP_of_pcmeta_sigmaHeap`).
  - **Remark 15** (`remark15_meta_sigmaHeap_under_maltsev_promise_npHard`).
- **`ZModLinear.lean` & `ZModLinearCorrectness.lean`**: Polynomial-time linear system solver `solveLinearMod` over $\mathbb{Z}/d\mathbb{Z}$ ($d \ge 1$) via prime-power factorization, $p$-adic valuation diagonalization, and Chinese Remainder lifting (`computableInPolyTime_solveLinearMod`, `solveLinearMod_eq_true_iff`).
- **`AbelianHeapCSP.lean`**: Uniform polynomial-time algorithm `solveAbelianHeapCSP` for structures with an abelian heap polymorphism (`uniformCSP_sigmaAbHeap_in_P`) and **Corollary 19** (`corollary19_pcmeta_sigmaAbHeap_sigmaMaltsev_in_P`, `corollary19_pmeta_sigmaAbHeap_sigmaMaltsev_in_P`).
- **`MaltsevOps.lean`, `MaltsevFrame.lean`, `MaltsevLoop.lean`, `MaltsevCSP.lean`**: Full formalization of the Bulatov–Dalmau compact-representation algorithm (`solveMaltsevCSP`), establishing semiuniform polynomial-time tractability for Maltsev CSPs (`semiuniformCSP_sigmaMaltsev_in_P`) and **Corollary 11** (`corollary11_pcmeta_iff_uniformCSP`).

## Formalization Notes

Three local nonemptiness / positivity conditions left implicit in the prose statements of the source paper (`paper.md`) are made explicit in the formal statements and paired with compiling witnesses:

1. **Lemma 9 (nonempty relation guard):** In `paper.md` (Section 6), Lemma 9 is stated for any $R \subseteq G^k$. For $R = \emptyset$, the empty relation is vacuously preserved by $x y^{-1} z$ whereas every left coset $gH$ is nonempty (containing $g$). The formalization adds `(hR : R.Nonempty)` in `Papers.lipics_icalp_2026_169.lemma9_coset_iff` and exhibits the empty counterexample in `Papers.lipics_icalp_2026_169.lemma9_empty_counterexample`.
2. **Lemma 10 (nonempty domain guard):** In `paper.md` (Section 6), Lemma 10 is stated for an arbitrary relational structure $\mathfrak{B}$. When the domain $A$ is empty (represented by `RelStructure.mk 0 []`), the unique ternary operation $A^3 \to A$ is vacuously a heap polymorphism whereas $A$ supports no group identity element $e \in A$. The formalization adds `[Nonempty A]` (respectively `0 < B.card`) in `Papers.lipics_icalp_2026_169.lemma10_cosetGenerating_iff_heap` and `Papers.lipics_icalp_2026_169.RelStructure.isCosetStructure_iff_satisfies_sigmaHeap`, and records the empty-structure counterexample in `Papers.lipics_icalp_2026_169.lemma10_empty_counterexample`.
3. **Lemma 17 (positive parameter guard):** In `paper.md` (Section 7), Lemma 17 quantifies over $m \in \mathbb{N}$ for the dihedral group $D_{4m}$. When $m = 0$, $D_0$ does not form a finite dihedral group of order $4m$ with subgroups of order two (and the paper itself specifies $n \ge 1$ when introducing $D_{2n}$ just above Lemma 17). The formalization states `Papers.lipics_icalp_2026_169.lemma17_dihedral_orderTwoCosets` and `Papers.lipics_icalp_2026_169.lemma17_dihedral_orderTwoCosets_pair` under the explicit hypothesis `(hm : 0 < m)`.

In keeping with the paper's standing convention that all relational structures considered in CSPs and polymorphism conditions have finite nonempty domains (`0 < B.card`) and well-formed tuple lengths (`B.WellFormed`), computational problem definitions (`Meta`, `PMeta`, `PCMetaInP`, `UniformCSP`, `SemiuniformCSPInP`) carry these structural well-formedness and domain-positivity invariants directly on instances.
