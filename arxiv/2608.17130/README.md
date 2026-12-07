# Caged Retractions of Polymatroids (`arXiv:2608.17130`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All numbered definitions, lemmas, propositions, theorems, and corollaries in Ari Pomeranz,
*Caged Retractions of Polymatroids* (`arXiv:2608.17130`), Sections 2–7, hold unconditionally as
stated under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### Boundary Condition Note

- **Section 2.1, unnumbered preliminary simplex example (`Caged_Retraction.tex`, line 131)**:
  - **Source text**: *"For any $n, r \in \mathbb{Z}_{\ge 0}$, $\Delta_n^r$ is an M-convex set."*
  - **Boundary detail**: Definition 2.1 (`Caged_Retraction.tex`, line 73) requires an M-convex set
    $J \subseteq \mathbb{N}^n$ to be nonempty ($J \ne \varnothing$). When $n = 0$ and $r \ge 1$, the
    discrete simplex $\Delta_0^r = \{\alpha \in \mathbb{N}^0 \mid |\alpha| = r\}$ is empty.
  - **Formalization**:
    - `Papers.arxiv_2608_17130.isMConvexSetOfRank_simplex` proves M-convexity whenever
      `(simplex n r).Nonempty`.
    - `Papers.arxiv_2608_17130.isMConvexSetOfRank_simplex_iff` establishes the exact iff
      characterization `IsMConvexSetOfRank n r (simplex n r) ↔ r = 0 ∨ 0 < n`.
    - `Papers.arxiv_2608_17130.not_isMConvexSet_simplex_zero_one` witnesses
      `¬ IsMConvexSet (simplex 0 1)` at $(n, r) = (0, 1)$.

## Source & Attribution

- **Title**: *Caged Retractions of Polymatroids*
- **Author(s)**: Ari Pomeranz
- **Copyright**: Copyright © 2026 Ari Pomeranz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17130 (`arXiv:2608.17130v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Ari Pomeranz, *Caged Retractions of Polymatroids* (`arXiv:2608.17130`), covering Sections 2 through 7 of the paper together with two reusable library modules (`PaperLib.Algebra.Hyperstructure.Tract` and `PaperLib.Combinatorics.MatroidHodge.LorentzianTruncation`):

1. **Polymatroids, Cages, and Embedded Minors (§2)**: Cryptomorphism between M-convex sets in $\mathbb{N}^n$ and discrete polymatroid rank functions, minimal cages $\delta_J^+$, matroids as $\mathbf{1}$-caged polymatroids, and deletion, contraction, translation, and embedded minors.
2. **Caged Retractions, Fiber Structure, and Sections (§3)**: The $\kappa$-retraction $\mathrm{Ret}_\kappa(J)$ as the coordinatewise maximal elements of $\mathrm{proj}_\kappa(J)$, M-convexity of $\mathrm{Ret}_\kappa(J)$, $J^{\max_\kappa}$, fibers, and section-defining vectors $S$, the Structure Theorem expressing $J^{\max_\kappa}$ via translated sections, and the explicit bijection between elementary deletion-then-translation retraction sequences (up to permutation within deletions and translations) and global section-defining vectors.
3. **Weak-Map Galois Connections, Polymatroid Union, and Bipartite Induction (§4)**: Equivalence of weak-map orders on M-convex sets and polymatroid rank functions, the Galois connections $\iota_\kappa \dashv \mathrm{Ret}_\kappa$ and $\jmath_\kappa \dashv \mathrm{Ret}_\kappa$, the rank-function formula for $\mathrm{Ret}_\kappa$, $\kappa$-caged polymatroid union and caged disjoint basis theorems, and polymatroid/matroid bipartite induction.
4. **Tracts and Formal Exponential Generating Functions (§5)**: Baker–Lorscheid tracts (field, Krasner, and tropical tracts), formal exponential generating functions $\mathcal{E}_F(w)$, projective equivalence, embedded minor operators ($f \setminus \nu$, $f / \mu$, $T_\tau f$), polynomial truncation/derivative/integration bridges, and section retractions $\mathrm{Ret}_\kappa^\tau(f)$.
5. **Lorentzian Generating Functions (§6)**: Preservation of the Lorentzian property under deletion, contraction, valid translation, and section retraction; projective equivalence of $\mathrm{Ret}_\kappa^\tau(f)$ across all section-defining vectors $\tau \in S$ via the off-diagonal rank-one Hessian lemma; canonical sum retraction $\mathrm{Ret}_\kappa^{\mathrm{sum}}(f)$ (recovering the multi-affine part at $\kappa = \mathbf{1}$); and Lorentzian $\kappa$-caged union products.
6. **Representations over Near-Idempotent Tracts and Foundations (§7)**: Strong Grassmann–Plücker representations over near-idempotent tracts, Krasner representations, Baker–Lorscheid polymatroid foundations $F_J$, preservation of representations under embedded minors and section retractions, projective equivalence of $\mathrm{Ret}_\kappa^\tau(f)$ for all $\tau \in S$, and section-independence of the induced foundation homomorphism $F_{\mathrm{Ret}_\kappa(J)} \to F_J$.

## Module & Theorem Map

Umbrella module: `Papers/arxiv_2608_17130.lean` (`Papers.arxiv_2608_17130`).

| Module | Paper Coverage | Selected Lean Declarations |
|:--- |:--- |:--- |
| `Defs.lean` | §2 vector preliminaries | `Papers.arxiv_2608_17130.vecSum`, `Papers.arxiv_2608_17130.vecSize`, `Papers.arxiv_2608_17130.simplex`, `Papers.arxiv_2608_17130.elemExch` |
| `Cryptomorphism.lean` | §2.1 Defs 2.1–2.3 & 2.6, Thm 2.4, Ex 2.5, Cor 2.7 | `Papers.arxiv_2608_17130.IsMConvexSet`, `Papers.arxiv_2608_17130.IsPolymatroidRank`, `Papers.arxiv_2608_17130.mConvexEquivPolymatroidRank`, `Papers.arxiv_2608_17130.isMConvexSetOfRank_simplex`, `Papers.arxiv_2608_17130.matroidToMConvex_unif`, `Papers.arxiv_2608_17130.isCaged_mConvexOfRank_iff`, `Papers.arxiv_2608_17130.isCagedRank_iff_singleton` |
| `EmbeddedMinors.lean` | §2.2 Def 2.8, Rem 2.9, Ex 2.10, Prop 2.11 | `Papers.arxiv_2608_17130.deleteMConvex`, `Papers.arxiv_2608_17130.contractMConvex`, `Papers.arxiv_2608_17130.translateMConvex`, `Papers.arxiv_2608_17130.maxVec_deleteMConvex`, `Papers.arxiv_2608_17130.example_contraction_cage`, `Papers.arxiv_2608_17130.EmbeddedMinor` |
| `RetractionDefs.lean` | §3.1 Defs 3.1–3.3, Thm 3.5, Lem 3.20 | `Papers.arxiv_2608_17130.kproj`, `Papers.arxiv_2608_17130.kmax`, `Papers.arxiv_2608_17130.retract`, `Papers.arxiv_2608_17130.isMConvexSet_retract`, `Papers.arxiv_2608_17130.exists_kmax_ge_kproj`, `Papers.arxiv_2608_17130.sectionVectors` |
| `RetractionStructure.lean` | §§3.2–3.3 Fiber Structure & Embedded Minors | `Papers.arxiv_2608_17130.Jmax_size_description`, `Papers.arxiv_2608_17130.isMConvexSet_kmax`, `Papers.arxiv_2608_17130.fibers_are_translations`, `Papers.arxiv_2608_17130.structure_theorem_for_mconvex`, `Papers.arxiv_2608_17130.sectionVectors_saturate_coordinates`, `Papers.arxiv_2608_17130.retract_retract_of_le`, `Papers.arxiv_2608_17130.retract_isEmbeddedMinor` |
| `RetractionSections.lean` | §3.3 Ex 3.4, Thm 3.18, Cor 3.19, Lem 3.21 | `Papers.arxiv_2608_17130.example_retract_2_1`, `Papers.arxiv_2608_17130.example_retract_two_paths`, `Papers.arxiv_2608_17130.sections_and_embedded_minors`, `Papers.arxiv_2608_17130.description_of_embedded_minor`, `Papers.arxiv_2608_17130.isMConvexSet_sectionVectors`, `Papers.arxiv_2608_17130.isMConvexSetOfRank_simplex_iff` |
| `GaloisPosets.lean` | §§4.1–4.2 Weak-Map Posets & Galois Connections | `Papers.arxiv_2608_17130.equivalence_of_posets`, `Papers.arxiv_2608_17130.mConvOrderIsoPMat`, `Papers.arxiv_2608_17130.cagedMConvOrderIsoCagedPMat`, `Papers.arxiv_2608_17130.retract_galoisConnection`, `Papers.arxiv_2608_17130.rankRetract_galoisConnection`, `Papers.arxiv_2608_17130.rankOfMConvex_retract`, `Papers.arxiv_2608_17130.mConvexOfRank_rankRetract` |
| `UnionAndInduction.lean` | §§4.3–4.4 Polymatroid Union & Bipartite Induction | `Papers.arxiv_2608_17130.isMConvexSet_minkowskiSum`, `Papers.arxiv_2608_17130.rankOfMConvex_polymatroidUnion`, `Papers.arxiv_2608_17130.matroid_union`, `Papers.arxiv_2608_17130.caged_disjoint_basis`, `Papers.arxiv_2608_17130.disjoint_basis_theorem`, `Papers.arxiv_2608_17130.bipartite_induction_rank`, `Papers.arxiv_2608_17130.matroid_bipartite_induction`, `Papers.arxiv_2608_17130.rankOfMConvex_cagedBipartiteInd` |
| `TractAndGenFuns.lean` | §§5.1–5.2 Tracts & Generating Function Minors | `Papers.arxiv_2608_17130.ExpGenFun`, `Papers.arxiv_2608_17130.ProjEquiv`, `Papers.arxiv_2608_17130.gfDelete`, `Papers.arxiv_2608_17130.gfContract`, `Papers.arxiv_2608_17130.gfTranslate`, `Papers.arxiv_2608_17130.isMConvexGenFun_gfDelete`, `Papers.arxiv_2608_17130.isMConvexGenFun_gfContract`, `Papers.arxiv_2608_17130.isMConvexGenFun_gfTranslate` |
| `GeneratingFunctions.lean` | §5.2 Rem 5.8 & Section Retraction $\mathrm{Ret}_\kappa^\tau(f)$ | `Papers.arxiv_2608_17130.toMvPolynomial`, `Papers.arxiv_2608_17130.toMvPolynomial_gfDelete`, `Papers.arxiv_2608_17130.toMvPolynomial_gfContract`, `Papers.arxiv_2608_17130.gfRetract`, `Papers.arxiv_2608_17130.gfRetract_eq_gfTranslate_gfDelete` |
| `LorentzianMinors.lean` | §6.1 Def 6.1, Thm 6.2, Cor 6.3, Exs 6.4–6.5 | `Papers.arxiv_2608_17130.IsLorentzianGenFun`, `Papers.arxiv_2608_17130.isLorentzianGenFun_iff_def`, `Papers.arxiv_2608_17130.isLorentzianGenFun_gfDelete`, `Papers.arxiv_2608_17130.isLorentzianGenFun_gfContract`, `Papers.arxiv_2608_17130.isLorentzianGenFun_gfTranslate`, `Papers.arxiv_2608_17130.isLorentzianGenFun_gfRetract`, `Papers.arxiv_2608_17130.example_lorentzian_sections` |
| `LorentzianRetraction.lean` | §6.2 Lem 6.6–Cor 6.12 | `Papers.arxiv_2608_17130.rank_offDiag_le_one_of_card_pos_eigenvalues`, `Papers.arxiv_2608_17130.projective_eq_of_lorentzian_sections`, `Papers.arxiv_2608_17130.all_lorentzian_sections_projectively_equiv`, `Papers.arxiv_2608_17130.gfRetractSum`, `Papers.arxiv_2608_17130.isLorentzianGenFun_gfRetractSum`, `Papers.arxiv_2608_17130.isLorentzianGenFun_multiAffinePart`, `Papers.arxiv_2608_17130.lorentzian_caged_union` |
| `TractFoundations.lean` | §7.1 Defs 7.1–7.2 & Polymatroid Foundations | `Papers.arxiv_2608_17130.IsStrongGPGenFun`, `Papers.arxiv_2608_17130.isStrongGPGenFun_krasnerRep`, `Papers.arxiv_2608_17130.CrossRatioAddGroup`, `Papers.arxiv_2608_17130.foundationIdeal`, `Papers.arxiv_2608_17130.PolymatroidFoundation` |
| `TractRepresentations.lean` | §7.2 Thm 7.3, Cor 7.4, Thm 7.5, Cor 7.6 & Functoriality | `Papers.arxiv_2608_17130.embedded_minors_preserve_representations`, `Papers.arxiv_2608_17130.isStrongGPGenFun_gfRetract`, `Papers.arxiv_2608_17130.representations_projective_equivalence`, `Papers.arxiv_2608_17130.all_representation_sections_projectively_equiv`, `Papers.arxiv_2608_17130.foundationRetractHom`, `Papers.arxiv_2608_17130.foundationRetractHom_eq_of_section` |

See `## Formalization Notes` for formalization notes on minor boundary conventions in the source text.
