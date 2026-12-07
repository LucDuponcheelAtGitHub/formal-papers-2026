# Pauli Supported Invariants for Periodic Graphs-Derived Hamiltonians

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Pauli Supported Invariants for Periodic Graphs-Derived Hamiltonians*
- **Author(s)**: Sarah Chehade, Andrew Vlasic, Rebekah Herrman, Rick Mukherjee
- **Copyright**: Copyright © 2026 Sarah Chehade, Andrew Vlasic, Rebekah Herrman, Rick Mukherjee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14209 (`arXiv:2609.14209v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, propositions, theorems, examples, remarks,
and cut-and-project constructions in Sections 2 through 7 of `arXiv:2609.14209v1`, verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no additional axioms or
unproved assumptions. All paper-specific declarations live inside
`namespace Papers.arxiv_2609_14209` and are built on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (including `SimpleGraph`, `EuclideanSpace`, `Submodule.span`/`ZSpan`,
`QuantumInformation.pauliNMat`, `QuantumInformation.pauliNBasis`, `LieAlgebra.Unitary.u`,
`LieAlgebra.IsSymmetricDecomposition`, `Matrix.unitaryGroup`, and `NormedSpace.exp`).

The numerical Python/NetworkX/NumPy experiments in Section 6.3 (*Empirical Experiments*, Table 1)
are empirical computations and are outside the formal proof scope.

## Formalization Notes

- **Graph distances and hop balls**: Hop balls $B_h^G(v) = \{u \in V : d_G(u, v) \le h\}$ are
  defined via extended graph distance `SimpleGraph.edist` so unreachable vertices in disconnected
  graphs are excluded; on connected graphs this agrees with `SimpleGraph.dist`.
- **Canonical rooted vertex ordering**: To formalize the paper's canonical ordering convention
  without assuming an abstract choice function, each finite rooted induced ball $(G[B_h^G(v)], v)$
  is assigned the lexicographically minimal adjacency matrix over all bijections
  $\pi : \mathrm{Fin}\,m \simeq B_h^G(v)$ sending $0 \mapsto v$.
- **Qubit padding and Pauli root sets**: Multi-qubit Pauli expansions reuse the orthonormal
  Hilbert–Schmidt basis in `PaperLib.LinearAlgebra.QuantumInformation.PauliBasis`. Local root
  sets $R_h^G(v)$ are formalized both at fixed qubit dimension $n$ and at minimal qubit dimension
  $n = \lceil \log_2 |B_h^G(v)| \rceil$ graded by `n` so global unions $R_h^G = \bigcup_{v \in V}
  R_h^G(v)$ remain well-typed even when ball sizes vary across orbits.
- **Skew-Hermitian Lie generators**: In Section 6, Pauli strings $\bm{\sigma}$ in a root set are
  embedded into $\mathfrak{u}(2^n)$ via $\bm{\sigma} \mapsto i P_{\bm{\sigma}}$, matching the
  skew-Hermitian convention $H_h^G(v) = -i A_h^G(v) \in \mathfrak{u}(2^n)$.

## Section-to-Module Map

| Source section (`sn-main.tex`) | Lean module | Main results |
| :--- | :--- | :--- |
| Section 2 (Preliminaries, Defs. 1–7, Prop. 2.1, Remark 1) | `Papers/arxiv_2609_14209/CrystalGraphs.lean` | `IsFullLattice`, `IsPeriodicSet`, `IsSpaceGraph`, `IsSpaceGraph.translationAut`, `IsFundamentalDomain`, `isFundamentalDomain_zspan`, `unitCell`, `motif`, `SpaceGraphEquiv`, `latticeIsoLinearEquiv` |
| Section 2 (Examples 1 & 2: square & honeycomb lattices) | `Papers/arxiv_2609_14209/CrystalExamples.lean` | `isFundamentalDomain_square`, `isSpaceGraph_square`, `unitCell_squareGraph`, `isFundamentalDomain_honeycomb`, `isSpaceGraph_honeycomb`, `unitCell_honeycombGraph` |
| Section 3 (Neighborhoods, Defs. 8–9, Thm. 3.1, Remark 2, 1D infinite edge-span) | `Papers/arxiv_2609_14209/Neighborhoods.lean` | `hopBall`, `unitCellDiameter`, `edgeSpan`, `extendedUnitCell`, `locallyFinite_of_finite_edgeSpan`, `exists_hop_bound_extendedUnitCell`, `exists_hop_bound_unitCell`, `not_finite_edgeSpan_completeInt1D` |
| Section 4 (Local invariant, Def. 10, Prop. 4.1, Thm. 4.2) | `Papers/arxiv_2609_14209/LocalInvariant.lean` | `canonicalRootedAdjMatrix`, `padMatrix`, `localHamiltonian`, `localRootSet`, `globalRootSet`, `localRootSet_translateVertex`, `globalRootSet_eq_of_spaceGraphEquiv` |
| Section 5 (Root separation, Defs. 11–12, Prop. 5.1, Thm. 5.2) | `Papers/arxiv_2609_14209/RootSeparation.lean` | `IsRootSeparated`, `eventualRootSepRadius`, `isRootSeparated_iff_unitCell`, `nonempty_iso_hopBall_of_localRootSet_eq`, square/honeycomb edge-spans, 2-orbit periodic comb witness |
| Section 6 (Lie-algebraic structures, Defs. 13–15, Prop. 6.1, Thm. 6.2) | `Papers/arxiv_2609_14209/LieStructure.lean`, `Papers/arxiv_2609_14209/LieWitnesses.lean` | `unitaryAd`, `lieSpan_unitaryAd`, `lieClosure_unitaryConj`, `IsDiagCartanSubalgebra`, `IsCartanDecomposition`, `IsKAKDecomposition`, `theorem_cartan_equivariance`, `theorem_kak_equivariance`, $\mathfrak{su}(2)$ SWAP KAK and $\mathfrak{sl}_2(\mathbb{R})$ Cartan witnesses |
| Section 7 (Aperiodic structures, Defs. 16–18, Thm. 7.1, Sec. 7.1 Cut-and-Project) | `Papers/arxiv_2609_14209/Aperiodic.lean` | `IsAperiodic`, `RootedHopEquiv`, `HasFiniteLocalComplexity`, `rootSetOfClass`, `finite_range_localRootSet_of_flc`, broken-line aperiodic FLC witness, `cutAndProjectSet`, irrational-slope injectivity witness |
| Supporting reusable library | `PaperLib/LinearAlgebra/QuantumInformation/PauliBasis.lean` | `QuantumInformation.normalizedHSInner`, `QuantumInformation.normalizedHSInner_pauliNMat`, `QuantumInformation.pauliNBasis`, `QuantumInformation.eq_sum_pauliNCoeff`, `QuantumInformation.pauliNSupport` |
