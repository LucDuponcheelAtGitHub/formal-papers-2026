# Automated Classification of Homeostasis Structure in Input-Output Networks (`arXiv:2603.08882v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Xinni Lin, Fernando Antoneli, and Yangyang Wang**, *Automated
Classification of Homeostasis Structure in Input-Output Networks* (`arXiv:2603.08882v1`,
`Manuscript.tex`).

## Scope and Verification Summary

- **Axioms**: Every theorem in `Papers.arxiv_2603_08882` and its supporting library modules in
  `PaperLib.Dynamics.Homeostasis` is proved unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or megatheorems.
- **Coverage**: All compiled definitions, lemmas, propositions, theorems, corollaries, algorithmic
  reductions, and biological network case studies in Sections 2–4 and Appendices A–B of
  `arXiv:2603.08882v1` are formalized faithfully on canonical `Mathlib` and
  `PaperLib.Dynamics.Homeostasis` carriers.
- **Errata**: One discrepancy in Subsection 2.1.1, Theorem `\label{THM:APPENDAGE_NET}`
  (`Manuscript.tex`, lines 471–480), is documented in [Formalization Notes](#formalization-notes) together with a
  compiling counterexample on the paper's 4-node Zinc network
  (`Papers.arxiv_2603_08882.zincCoreDigraph_appendage_vs_regulatory_scc`) and the sharp repaired
  regulatory-SCC factorization theorem (`Papers.arxiv_2603_08882.thm_appendage_net_repaired`).
- **Note on Subsection 4.5 (Glutathione network)**: Figures 16 and 17 omit unlabelled internal edges
  that are not specified in `Manuscript.tex` (see Remark at lines 1436–1440). The formalization
  proves the general single-structural-block collapse theorem
  (`single_structural_block_of_two_superSimple`), its specialization to both input configurations
  (`13 → 14` and `17 → 14`), and a concrete 34-node consistency digraph witness without inventing
  unspecified biochemical arrows.

## Module Map

### Paper Modules (`Papers/arxiv_2603_08882/`)

Exported by [`Papers/arxiv_2603_08882.lean`](Papers/arxiv_2603_08882/) in
`namespace Papers.arxiv_2603_08882`:

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| [`InputEqOutput.lean`](Papers/arxiv_2603_08882/InputEqOutput.lean) | Sec. 2.1, Subsec. 2.1.1 | Infinitesimal/perfect homeostasis, Cramer's rule, SISO core reduction, input = output (`ι = o`) theory, Zinc counterexample & sharp repair of `\label{THM:APPENDAGE_NET}`. |
| [`AugmentedMISO.lean`](Papers/arxiv_2603_08882/AugmentedMISO.lean) | Subsec. 2.2 | Single-input multiple-input-node augmentation, MISO Cramer/gradient formula, vector determinant, pleiotropic vs. coincidental dichotomy & strict witnesses. |
| [`ClassificationAlgorithm.lean`](Papers/arxiv_2603_08882/ClassificationAlgorithm.lean) | Subsec. 2.1.2, Subsec. 2.3, Sec. 3 | Computable `Fin n` core/path/node classifier, unified SISO soundness & irreducibility (`ι ≠ o` and `ι = o`), reduction of multi-input-node & MISO networks to SISO classification. |
| [`BenchmarkCholesterol.lean`](Papers/arxiv_2603_08882/BenchmarkCholesterol.lean) | Sec. 3, Subsec. 4.1, App. A | 12-node benchmark classification & determinant factorization; 12-node cholesterol ODEs, block factorization & irreducibility; conservation-law elimination. |
| [`ChemotaxisDopamine.lean`](Papers/arxiv_2603_08882/ChemotaxisDopamine.lean) | Subsec. 4.2, Subsec. 4.3, App. B | *E. coli* chemotaxis MWC ODEs, counterweight block vanishing, linearly stable perfect homeostasis witness; 10-node dopamine augmented network & Appendix B factorization. |
| [`OneCarbonMetabolism.lean`](Papers/arxiv_2603_08882/OneCarbonMetabolism.lean) | Subsec. 4.4 (Table 5, Figs. 13–14) | 17-node hepatic one-carbon digraph, 18-node `MTHFR`-augmented digraph, core equivalence across all 4 configurations, `met → cho` (54 paths) & `met → hcy` (45 paths) classifications. |
| [`OneCarbonMTHFR.lean`](Papers/arxiv_2603_08882/OneCarbonMTHFR.lean) | Subsec. 4.4 (Fig. 15) | `MTHFR → cho` and `MTHFR → hcy` structural and appendage classifications. |
| [`OneCarbonPleiotropy.lean`](Papers/arxiv_2603_08882/OneCarbonPleiotropy.lean) | Subsec. 4.4 (Figs. 13–15) | Shared irreducible common factors for choline (`cho`, pleiotropic), non-existence of common irreducible factors for homocysteine (`hcy`, purely coincidental), and linearly stable admissible ODE witnesses. |
| [`GlutathioneZinc.lean`](Papers/arxiv_2603_08882/GlutathioneZinc.lean) | Subsec. 4.5, Subsec. 4.6 | 34-node glutathione single-structural-block collapse theorem & consistency witness; 4-node nonlinear Zinc ODEs, Jacobian admissibility, and regulatory SCC factorization. |

### Reusable Library Modules (`PaperLib/Dynamics/Homeostasis/`)

Paper-independent finite-digraph homeostasis theory shared across dynamical systems formalizations:

- `PaperLib.Dynamics.Homeostasis.Basic`: finite directed graphs, `ιo`-simple paths, simple/super-simple/appendage nodes, admissible SISO dynamical systems, and Cramer's rule.
- `PaperLib.Dynamics.Homeostasis.CoreReduction`: SISO core subnetwork reduction and formal Jacobian core factorization.
- `PaperLib.Dynamics.Homeostasis.Factorization`: strongly connected components, appendage components, no-cycle condition, and super-simple node linear ordering.
- `PaperLib.Dynamics.Homeostasis.CycleSeparation`: cycle separation and interval attachment of appendage components to super-simple subnetworks.
- `PaperLib.Dynamics.Homeostasis.BlockIrreducibility`: full indecomposability and irreducibility of formal Jacobian block determinants over `MvPolynomial`.
- `PaperLib.Dynamics.Homeostasis.BlockFactorization`: complete SISO homeostasis matrix block-triangular factorization into irreducible appendage and structural factors.
- `PaperLib.Dynamics.Homeostasis.MultipleInput`: multiple-input-node SISO and MISO dynamical systems, augmented input-output digraphs, and generalized homeostasis matrices.
- `PaperLib.Dynamics.Homeostasis.VectorDeterminant`: MISO vector determinants, common irreducible factors, and pleiotropic vs. coincidental homeostasis theory.

## Source & Attribution

- **Title**: *Automated Classification of Homeostasis Structure in Input-Output Networks*
- **Author(s)**: Xinni Lin, Fernando Antoneli, Yangyang Wang
- **Copyright**: Copyright © 2026 Xinni Lin, Fernando Antoneli, Yangyang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08882 (`arXiv:2603.08882v1`); arXiv q-bio.MN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file documents mathematical discrepancies identified while formalizing
Xinni Lin, Fernando Antoneli, and Yangyang Wang, *Automated Classification of Homeostasis Structure
in Input-Output Networks* (`arXiv:2603.08882v1`, `Manuscript.tex`).

### 1. Subsection 2.1.1, Theorem `\label{THM:APPENDAGE_NET}` (`Manuscript.tex`, lines 471–480)

- **Source version and location**: `arXiv:2603.08882v1`, `Manuscript.tex`,
  Subsection 2.1.1 (*Input = Output Networks*), Theorem `\label{THM:APPENDAGE_NET}` (lines 471–480).
- **Compiled statement**: For an input = output network $\mathcal{G}$ ($\iota = o$), Theorem
  `\label{THM:APPENDAGE_NET}` states that (1) the appendage subnetwork $\mathcal{A}_{\mathcal{G}}$
  equals the subnetwork generated by all regulatory nodes, and (2) the irreducible factors of
  $\det(H)$ correspond to the appendage path components $\mathcal{A}_k$ of
  $\mathcal{A}_{\mathcal{G}}$ and are given by $\det(J(\mathcal{A}_k))$.
- **Mathematical discrepancy**:
  1. By Lemma `\label{THM:APPENDAGE}` (`Manuscript.tex`, lines 464–469), every node of an
     $\iota = o$ network — including the input-output node $\iota$ itself — is an appendage node,
     so the vertex set of $\mathcal{A}_{\mathcal{G}}$ is the full vertex set $V$, whereas the
     regulatory subnetwork (`\label{homeostasis_matrix_definition}`, lines 435–449) is induced on
     the regulatory nodes $V \setminus \{\iota\}$.
  2. Consequently, in a core $\iota = o$ network, every regulatory node lies on a directed closed
     walk through $\iota$, so $\mathcal{A}_{\mathcal{G}} = \mathcal{G}$ is strongly connected and
     has only a single appendage path component ($V$), whereas $\det(H)$ factors over the strongly
     connected components of the regulatory subnetwork induced on $V \setminus \{\iota\}$. This
     matches the paper's own Subsection 4.6 analysis (`Manuscript.tex`, lines 1547–1555, Figure 18)
     of the 4-node Zinc homeostasis network, where removing the input-output
     node $x_1$ yields the two regulatory strongly connected components $\{x_2, x_3\}$ and $\{x_4\}$
     rather than the single 4-node strongly connected component of $\mathcal{A}_{\mathcal{G}}$.
  3. In addition, if $\mathcal{G}$ is not assumed to be core, any strongly connected component $C$
     of the regulatory subnetwork lying outside the core subnetwork $\mathcal{G}_c$ has $\det(J(C))$
     dividing $\det(J)$, which is nonzero at every linearly stable equilibrium and therefore cannot
     vanish to induce infinitesimal homeostasis.
- **Lean counterexample**:
  [`Papers.arxiv_2603_08882.zincCoreDigraph_appendage_vs_regulatory_scc`](Papers/arxiv_2603_08882/InputEqOutput.lean)
  proves on the 4-node core input = output Zinc network
  [`Papers.arxiv_2603_08882.zincCoreDigraph`](Papers/arxiv_2603_08882/InputEqOutput.lean) (coupled with the linearly
  stable admissible ODE witness
  [`Papers.arxiv_2603_08882.zincLinearField_admissible_stable_and_homeostatic`](Papers/arxiv_2603_08882/InputEqOutput.lean))
  that:
  - `IsCoreSISO zincCoreDigraph 0 0` holds;
  - `appendageVertexSet zincCoreDigraph 0 0 ≠ {v : Fin 4 | v ≠ 0}` (since `0 ∈ appendageVertexSet`);
  - `Nat.card (AppendageComponent zincCoreDigraph 0 0) = 1`, whereas
    `Nat.card (Digraph.SCC (regulatorySubnetwork zincCoreDigraph 0)) = 2`.
- **Repaired statement**:
  [`Papers.arxiv_2603_08882.thm_appendage_net_repaired`](Papers/arxiv_2603_08882/InputEqOutput.lean) (together with
  irreducibility of each strongly connected formal Jacobian block from
  `Dynamics.irreducible_det_formalJacobian_induce_of_stronglyConnected`) proves that
  `appendageVertexSet G ι ι \ {ι} = {v | v ≠ ι}`, `(sisoHomeostasisMatrix J ι ι).det` factors as
  the product of `det(J(C))` over strongly connected components
  `C : Digraph.SCC (regulatorySubnetwork G ι)`, and at any linearly stable equilibrium with nonzero
  input sensitivity, infinitesimal homeostasis holds if and only if `det(J(C)) = 0` for at least
  one strongly connected component `C` of the core regulatory subnetwork
  `regulatorySubnetwork (coreSubnetworkSISO G ι ι) ι_c` (or directly of
  `regulatorySubnetwork G ι` when `IsCoreSISO G ι ι`).
