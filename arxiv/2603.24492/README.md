# A Faster Polynomial-Space Algorithm for Hamiltonian Cycle Parameterized by Treedepth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Stefan Kratsch, *"A faster polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth"* (`arXiv:2603.24492`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All results in the paper (Sections 1–5: inclusion-exclusion counting of consistent matching pairs, four-variate tree-polynomial recurrences, deterministic $4^\tau n^{O(1)}$-time polynomial-space algorithm for $|\mathcal{M}_{w,\ell}|$, bipartite parity reduction and Isolation Lemma Monte-Carlo algorithm for Partial Cycle Cover, edge-subdivision reduction to general graphs, and reductions to Hamiltonian Cycle, Hamiltonian Path, $(s,t)$-Hamiltonian Path, Long Cycle, Long Path, and Min Cycle Cover) are formalized in `namespace Papers.arxiv_2603_24492`. One statement-wording discrepancy in `Lemma lemma:reducetobipartite` (`main.tex:619`) for disconnected graphs is documented with a compiling counterexample and sharp repair in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *A faster polynomial-space algorithm for Hamiltonian cycle parameterized by treedepth*
- **Author(s)**: Stefan Kratsch
- **Copyright**: Copyright (c) Stefan Kratsch
- **Source**: https://arxiv.org/abs/2603.24492v1 (`arXiv:2603.24492v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### Elimination forest vs. elimination tree in `Lemma lemma:reducetobipartite` (`main.tex:619`, `arXiv:2603.24492`)

In `arXiv:2603.24492`, the statement of Lemma `lemma:reducetobipartite` (`main.tex:616-620`) takes a graph $G$ together with an elimination *forest* $\mathcal{T}$ of depth $\tau$ and states that the edge-subdivided bipartite graph $G'$ admits *"an elimination tree $T'$ of depth at most $\tau + 1$"*. The proof (`main.tex:622-626`) constructs $T'$ by attaching each edge-subdividing vertex directly beneath one of its endpoints in $\mathcal{T}$, which increases the depth by at most $1$ and preserves the number of roots—producing an elimination *forest* of depth at most $\tau + 1$, rather than a single-root elimination tree when $G$ is disconnected.

- **Counterexample (under standard Lean axioms):** `Papers.arxiv_2603_24492.exists_disconnected_subdivide_no_elimTree_depth_add_one` (in `Papers/arxiv_2603_24492/Subdivision.lean`) proves that for the disconnected graph $G = K_3 \sqcup K_3$ (`twoTrianglesGraph`), there exists an elimination forest $T$ of depth $\tau = 3$, yet the subdivided graph $G' \cong C_6 \sqcup C_6$ admits no single-root elimination tree $T'$ of depth at most $\tau + 1 = 4$: the unique root $r$ of $T'$ can belong to at most one $C_6$ component, forcing the remaining $C_6$ component to lie strictly below $r$ and attain depth at least $5$.
- **Sharp repairs:** `Papers.arxiv_2603_24492.subdivideElimForest_depth_le` proves that for every graph $G$ and elimination forest $T$, `subdivideElimForest T` is an elimination forest for `subdivideGraph G` of depth at most `T.depth + 1`. Moreover, `Papers.arxiv_2603_24492.subdivideElimForest_isEliminationTree` proves that whenever $T$ is a single-root elimination tree (for example, when $G$ is connected), `subdivideElimForest T` is also a single-root elimination tree of depth at most `T.depth + 1`.
- **Downstream impact:** None. `Corollary` (`main.tex:665-667`), `Theorem theorem:main:partialcyclecover` (`main.tex:162-165`), and `Corollary corollary:main:applications` (`main.tex:167-170`) all require only an elimination forest of depth at most $\tau + 1$ for $G'$ and hold verbatim as stated.

### Computational model and encodings

- Deterministic time- and space-bounded algorithms (`theorem_algorithm_wdpm`) are stated using `Cslib.Complexity.ComputableInO` (backed by multi-tape Turing machines via `Cslib.GenericRAM.NativeCertificate.FactorTimePolySpace`) on concrete encodings (`UGraphInstance`, `ElimForestInput`, `WdpmInput`), with explicit depth equality `tauEst x.ef = (x.ef.elimForest hef).depth`.
- Randomized Monte-Carlo algorithms (`theorem_partialcyclecover_bipartite`, `corollary_partialcyclecover_general`, `theorem_main_partialcyclecover`, and `corollary_main_applications`) are stated using fair-coin multi-tape probabilistic Turing machines (`Turing.MultiTapePTM`) that halt within $C \cdot 4^{\tau} \cdot (|\text{input}| + 1)^E$ steps on every branch, satisfy the explicit all-branch workspace bound `machine.toNTM.RunsInSpace _ (C * (|input| + 1) ^ E)`, produce zero false positives (`PMF.pure [false]` on every NO-instance), and accept every YES-instance with probability at least $1/2$.
- For `Long Path`, the predicate `HasLongPath G ℓ` explicitly handles the convention $\ell = 0$ (every graph has a $0$-vertex path) alongside $\ell \ge 1$ (existence of a simple path on $\ell$ vertices, i.e., of edge-length $\ell - 1$, verified by `hasLongPath_iff_exists_ge`).

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2603_24492.lean` | Root umbrella importing all 15 submodules |
| `Papers/arxiv_2603_24492/Defs.lean` | Rooted/elimination forests & trees, partial cycle covers, consistent matching pairs, Isolation Lemma |
| `Papers/arxiv_2603_24492/InclusionExclusion.lean` | Section 3 inclusion-exclusion formula for $|\mathcal{M}_{w,\ell}|$ |
| `Papers/arxiv_2603_24492/TreePolynomials.lean` | Section 4 polynomials $P_{(v)}(J)$, $Q_{[v]}(J')$, recurrences, extraction lemma, coefficient bounds |
| `Papers/arxiv_2603_24492/CycleCovers.lean` | Section 5 bipartite $2^p$ parity theorem and Isolation Lemma weight bounds |
| `Papers/arxiv_2603_24492/Subdivision.lean` | Edge subdivision to bipartite graphs, depth bound, and `K₃ ⊔ K₃` elimination-tree counterexample |
| `Papers/arxiv_2603_24492/ProblemReductions.lean` | Combinatorial reductions for Hamiltonian Cycle/Path, $(s,t)$-Hamiltonian Path, Long Cycle/Path, Min Cycle Cover |
| `Papers/arxiv_2603_24492/PolyArithmetic.lean` | Dense 4-variate polynomial arithmetic with bit-length bounds and poly-time certificates |
| `Papers/arxiv_2603_24492/EncodedInstances.lean` | Binary/unary encodings of graphs, elimination forests, and `WdpmInput` with poly-time primitives |
| `Papers/arxiv_2603_24492/ComputePScheme.lean` | Stack-recursion scheme for Algorithm 1 (`ComputeP`) with correctness and space invariants |
| `Papers/arxiv_2603_24492/ComputePAlgorithm.lean` | Deterministic $4^\tau \cdot \mathrm{poly}(|x|)$ time, polynomial-space algorithm for $|\mathcal{M}_{w,\ell}|$ |
| `Papers/arxiv_2603_24492/SampleVerifySpace.lean` | Generic space- and time-bounded `MultiTapePTM` construction from deterministic verifier certificates |
| `Papers/arxiv_2603_24492/MonteCarlo.lean` | Bipartite Partial Cycle Cover Monte-Carlo algorithm (`theorem_partialcyclecover_bipartite`) |
| `Papers/arxiv_2603_24492/GeneralReduction.lean` | Encoded subdivision reduction and general Partial Cycle Cover algorithm |
| `Papers/arxiv_2603_24492/EncodedApex.lean` | Encoded apex-vertex graph and elimination-forest transformations |
| `Papers/arxiv_2603_24492/Applications.lean` | Monte-Carlo algorithms for all six application problems and joint non-vacuity witnesses |

## Main Results (Paper-to-Lean Mapping)

All Lean declarations below live in `namespace Papers.arxiv_2603_24492`.

| Paper item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem `theorem:main:partialcyclecover` (`main.tex:162-165`) | `theorem_main_partialcyclecover` | `GeneralReduction.lean` |
| Corollary `corollary:main:applications` (`main.tex:167-170`) | `corollary_main_applications`, `theorem_hamiltonian_cycle`, `theorem_hamiltonian_path`, `theorem_st_hamiltonian_path`, `theorem_long_cycle`, `theorem_long_path`, `theorem_min_cycle_cover` | `Applications.lean`, `ProblemReductions.lean` |
| Lemma (Isolation Lemma, `main.tex:211-213`) | `isolation_lemma`, `isolation_lemma_half` | `Defs.lean` |
| Lemma (`main.tex:245-247`) & Eq. (2) (`main.tex:256-259`) | `card_allReqs_eq_card_consistentMatchingPairs`, `card_consistentMatchingPairs_eq_ie_sum` | `InclusionExclusion.lean` |
| Lemma `lemma:qfromp` (`main.tex:300-305`) | `polyQ_eq_prod_children`, `polyQ_eq_one_of_isLeaf` | `TreePolynomials.lean` |
| Lemma `lemma:pfromq` (`main.tex:365-371`) | `polyP_eq_sum_polyQ` | `TreePolynomials.lean` |
| Claim (`main.tex:377-384`) | `edgeFactor_eq_sum_dsj` | `TreePolynomials.lean` |
| Lemma `lemma:wdpmfrompremptyset` (`main.tex:497-500`) | `coeff_polyP_root_eq_card_consistentMatchingPairs`, `coeff_prod_polyP_roots_eq_card_consistentMatchingPairs` | `TreePolynomials.lean` |
| Algorithm `algo:computep` (`main.tex:568-594`) | `computePScheme`, `eval_computePScheme`, `computePRootCert`, `computeForestPolyCert` | `ComputePScheme.lean`, `ComputePAlgorithm.lean` |
| Theorem `theorem:algorithm:wdpm` (`main.tex:601-604`) | `theorem_algorithm_wdpm`, `wdpmAlgo_eq_card_consistentMatchingPairs`, `wdpmCertificate_factorTimePolySpace` | `ComputePAlgorithm.lean` |
| Lemma `lemma:reducetobipartite` (`main.tex:616-620`) | `subdivideGraph_isBipartite`, `card_partialCycleCovers_subdivideGraph`, `hasPartialCycleCover_subdivideGraph_iff`, `subdivideElimForest_depth_le`, `subdivideElimForest_isEliminationTree`, `subdivideInput_spec`, `exists_disconnected_subdivide_no_elimTree_depth_add_one` | `Subdivision.lean`, `GeneralReduction.lean` |
| Theorem `theorem:partialcyclecover:bipartite` (`main.tex:630-633`) | `theorem_partialcyclecover_bipartite`, `card_consistentMatchingPairs_eq_sum_two_pow`, `two_pow_dvd_card_consistentMatchingPairs_of_empty`, `not_two_pow_dvd_card_consistentMatchingPairs_of_unique_weight` | `MonteCarlo.lean`, `CycleCovers.lean` |
| Corollary (`main.tex:665-667`) | `corollary_partialcyclecover_general` | `GeneralReduction.lean` |
| Joint non-vacuity witnesses (`C₄` bipartite & `K₄` non-bipartite) | `witness_c4_joint`, `witness_k4_joint` | `Applications.lean` |

### Upstream Library Reuse

This formalization builds directly on `Mathlib`, `Cslib`, and `CslibFrontier`, including:
- `Cslib.Probability.half_le_dens_minWeightSets_card_eq_one` (Isolation Lemma)
- `Cslib.Complexity.UGraphInstance` and `Cslib.BitString.uniformList`
- `Cslib.Algorithms.StackRecursion` (`Scheme`, `Invariant`, `FactorTimePolySpace`)
- `Cslib.GenericRAM.NativeCertificate` (`FactorTimePolySpace`, `ComputableInO`, `ComputableInPolyTime`) and `Cslib.GenericRAM.IndexFold`
- `Turing.MultiTapePTM` (`runClosed`, `runClosedConfigFrom`, `toNTM`) and `Turing.MultiTapeNTM.RunsInSpace`
- `Mathlib.Combinatorics.SimpleGraph` (`SimpleGraph`, `SimpleGraph.IsBipartite`, `SimpleGraph.Walk.IsCycle`, `SimpleGraph.Walk.IsHamiltonian`, `SimpleGraph.Subgraph.IsMatching`) and `Mathlib.Algebra.MvPolynomial`
