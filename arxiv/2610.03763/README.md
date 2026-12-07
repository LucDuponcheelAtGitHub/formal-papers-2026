# Arc-Disjoint Hamiltonian Paths in Cayley Digraphs with a Normal Difference Subgroup

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of SangHyun Park, *"Arc-disjoint Hamiltonian paths in Cayley digraphs with a normal difference subgroup"*, `arXiv:2610.03763v1` (`main.tex`).

## Formalization Notes

Source: SangHyun Park, *"Arc-disjoint Hamiltonian paths in Cayley digraphs with a normal difference subgroup"*, `arXiv:2610.03763v1` (`main.tex`).

None.

## Source & Attribution

- **Title**: *Arc-disjoint Hamiltonian paths in Cayley digraphs with a normal difference subgroup*
- **Author(s)**: SangHyun Park
- **Copyright**: Copyright © 2026 SangHyun Park (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03763 (`arXiv:2610.03763v1`, `arXiv:2610.03763v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, mathematical remark, concrete group example, sharpness construction, and self-contained Appendix A proof in `main.tex` (`arXiv:2610.03763v1`) is formalized inside `namespace Papers.arxiv_2610_03763` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved hypotheses. External supplementary checking scripts referenced at `main.tex:746` outside the paper's compiled text are not part of the staged LaTeX source, while all concrete finite witnesses and structural examples stated in Section 6 are proved directly in Lean.

## Shared Mathematical Carriers

- **Right Cayley digraphs and directed paths/cycles**: `Digraph.cayley G {a, b}`, `Digraph.IsDirectedPath`, and `Digraph.IsDirectedCycle` (`PaperLib.Combinatorics.Digraph.Cayley`, `PaperLib.Combinatorics.Digraph.DirectedPathCycle`).
- **Permutation cycle counts**: `TauCeti.orbitCount` (`TauCeti.GroupTheory.Perm.OrbitCount.Basic`).
- **Metacyclic and nilpotent finite groups**: `Group.IsMetacyclic` (`PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic`), `Group.IsNilpotent` (`Mathlib.GroupTheory.Nilpotent`), and `DihedralGroup 4` (`Mathlib.GroupTheory.SpecificGroups.Dihedral`, `PaperLib.GroupTheory.SpecificGroups.Dihedral`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_03763.lean` | Top-level umbrella re-exporting all 14 modules of the formalization. |
| `Papers/arxiv_2610_03763/CutBasics.lean` | Integer subset distance `setDist`, partial cut maps `cutMap` ($R_{D,s}$), formal permutation closures `cutClosure` ($Q_{D,s}$), Hamiltonian cut spectra `cutSpectrum` ($Z_q(D)$), cycle profiles `cutProfile` ($j_D(s)$), Lemma 3.1 endpoint divisors/reflection/parity, degenerate distances, and the odd central cut spectrum $Z_q((q-1)/2) = \{1, q\}$. |
| `Papers/arxiv_2610_03763/ConfinementSeq.lean` | Even-gap sequences in $\{0, \ldots, N\}$, boundary and internal weights, Definition 4.1 sector-filling (`IsSectorFilled`, `IsExactSectorFilled`) and exact/relaxed length bounds (`HasLengthBound`, `HasRelaxedLengthBound`), order reversal, and convex-hull restriction invariance. |
| `Papers/arxiv_2610_03763/Confinement.lean` | Alternating run counts `runCount`, Lemma 4.2 (at most four runs under sector filling), nested-hull confinement, Lemma 4.3 (four-run exclusion under the length inequality), Theorem 4.4 (confinement into a single gap), Remark 4.5 interlacing witness at $N = 10$, and Section 6.4 quantitative relaxed confinement $\varepsilon \ge \delta(\delta - 1)$. |
| `Papers/arxiv_2610_03763/Exceptional.lean` | Exceptional residue set `exceptionalSet` ($\mathcal{F}(q, B)$), even/odd cardinality bounds ($\le 4$ and $\le 6$) with sharp attainability at $(12, 5)$ and $(105, 4)$, involution and reflection symmetries, Lemma 5.2 (avoidance of three consecutive residues), and Lemma 5.3 (avoidance of three-term unit combinations fixing $B$). |
| `Papers/arxiv_2610_03763/CycleProfile.lean` | Step lattice `stepLattice` ($\Lambda_D$), primitive rays `internalPrimitiveRays` and multiplicities `rayMultiplicity`, Lemma A.3 residue-pairing multiplicity identity, and torus 1-chain algebraic intersection determinant $\det(U, V) = q \cdot I(\Gamma_1, \Gamma_2)$. |
| `Papers/arxiv_2610_03763/CycleProfileBridgeBase.lean` | Appendix A fixed-initial partial maps `fixedInitMap` ($P_d$) and closures `fixedInitPerm`, conjugation to `cutClosure`, closed-component 1-chains `orbitChain`, primitive cycle class `fixedInitClass`, and Lemma A.1 (`cut_move`). |
| `Papers/arxiv_2610_03763/CycleProfileBridge.lean` | Lemma A.2 (`local_crossing`, $\det(U_-, U_+) = q$ at a local minimum), Proposition 3.2 (`cutProfile_eq_profile`, `cutSpectrum_image_sub_one_eq`, `cutProfile_eq_setDist`, `card_sameCycle_cutClosure_of_internal`, `displacement_sameCycle_cutClosure_of_internal`), and the $(q, D, s) = (9, 2, 7)$ peak example. |
| `Papers/arxiv_2610_03763/SectorLength.lean` | Lemma 3.3 (`exact_sector_pairing`, `isExactSectorFilled_cutSpectrum`, `isSectorFilled_cutSpectrum`) and Lemma 3.4 (`mul_rayMultiplicity_le_pred`, `hasLengthBound_cutSpectrum`). |
| `Papers/arxiv_2610_03763/Reduction.lean` | Directed path/cycle arc sets, `AreArcDisjointHamiltonPaths`, `HasTwoArcDisjointHamiltonPaths`, `diffSubgroup`, Lemma 2.1 (arc forcing), Lemma 2.2 (closing distinct terminal cosets into Hamiltonian cycles and normalizing terminals into $H$), and intrinsic coordinates $(q, g, r, t)$ (`coordR`, `coordT`, `coordEquiv`). |
| `Papers/arxiv_2610_03763/CutRealization.lean` | Return state `stateB` ($B$), return residue `returnResidue` ($u_E$), `PrescribedCosetExtension`, `HasPrescribedExtension`, Lemma 2.3 (`exists_prescribedCosetExtension_of_cutSpectrum`), and cyclic $g = 1$ realization (`areArcDisjointHamiltonPaths_of_index_one`). |
| `Papers/arxiv_2610_03763/ExtensionReduction.lean` | Proposition 2.4 (`hasPrescribedExtension_iff_setDist_le_one`), distinctness of first paths for distinct subsets (`ne_of_prescribedCosetExtension_ne`), concrete metacyclic extension `CyclicExtension`, and abelian realization of arbitrary triples $(q, B, u)$ (`exists_abelian_group_prescribed_realization`). |
| `Papers/arxiv_2610_03763/Spectra.lean` | Theorem 1.3 (`setDist_cutSpectrum_of_even`, `setDist_cutSpectrum_eq_zero_of_odd_ne_central`, `nonempty_inter_cutSpectrum_of_odd_ne_central`, `setDist_cutSpectrum_central`), Proposition 5.1 (`mem_exceptionalSet_iff_one_lt_setDist`), Section 6.2 quadratic monomial invariance, and Section 6.4 multi-spectrum defect `jointCutDefect` with the $q = 20$ witness $(4, 6, 10)$. |
| `Papers/arxiv_2610_03763/Extension.lean` | Theorem 1.2 (`hasPrescribedExtension_iff_notMem_exceptionalSet`, `exists_hasPrescribedExtension_of_two_free_cosets`, `exists_single_free_coset_obstruction`), Theorem 1.1 (`hasTwoArcDisjointHamiltonPaths_of_normal_diffSubgroup`), finite abelian corollary (`hasTwoArcDisjointHamiltonPaths_of_commGroup`), Corollary 5.4 (`exists_generators_hasTwoArcDisjointHamiltonPaths_of_isMetacyclic`), and the $2^{g-3}$ lower bound on arc-disjoint Hamiltonian path pairs (`two_pow_sub_three_le_ncard_arcDisjointHamiltonPaths`). |
| `Papers/arxiv_2610_03763/Examples.lean` | Section 6.1 single-free-coset sharpness on $(12, 9, 1, 4)$ with endpoint pairs $(13, 0), (12, 1)$ and unused arcs $(0, 12), (1, 13)$, Section 6.1 nonabelian group $(84, 21, 37, 28)$ of order $1764$, and Section 6.3 nilpotent obstruction and normal-pair contrast on `DihedralGroup 4`. |
