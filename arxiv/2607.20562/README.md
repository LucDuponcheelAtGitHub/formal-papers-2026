# Sharp Bounds on Diminished Sombor Index (`arXiv:2607.20562v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Sharp Bounds on Diminished Sombor Index* by Meysam Taheri-Dehkordi, Amir Hossein Nokhodkar, and Gholam Hossein Fath-Tabar, verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Reference: Meysam Taheri-Dehkordi, Amir Hossein Nokhodkar, Gholam Hossein Fath-Tabar, *Sharp Bounds on Diminished Sombor Index*, `arXiv:2607.20562v1` (`22_1_.tex`).

None.

## Source & Attribution

- **Title**: *Sharp Bounds on Diminished Sombor Index*
- **Author(s)**: Meysam Taheri-Dehkordi, Amir Hossein Nokhodkar, Gholam Hossein Fath-Tabar
- **Copyright**: Copyright © 2026 Meysam Taheri-Dehkordi, Amir Hossein Nokhodkar, Gholam Hossein Fath-Tabar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.20562 (`arXiv:2607.20562v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every definition, lemma, proposition, theorem, corollary, equality characterization, and analytical remark comparison from `22_1_.tex` (`arXiv:2607.20562v1`) is formalized in `namespace Papers.arxiv_2607_20562` on finite simple graphs (`SimpleGraph V` with `[Fintype V] [DecidableRel G.Adj]`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Topological Indices**: Diminished Sombor index $DSO(G)$, harmonic index $H(G)$, and total irregularity index $irr_t(G)$, alongside the canonical `PaperLib` carriers for the first and second Zagreb indices ($M_1, M_2$), Randić index ($R$), geometric-arithmetic index ($GA$), Albertson irregularity ($Alb$), $\sigma$-irregularity ($\sigma$), inverse sum indeg index ($ISI$), forgotten index ($F$), hyper-Zagreb index ($HM$), Sombor index ($SO$), and adjacency spectral radius ($\lambda_1$).
- **Structural Parameter Bounds (Section 2)**: Extremal degree $(\Delta, \delta)$ upper bound and regular/bipartite-semiregular equality characterization, degree-spread comparison, adjacency spectral radius bound via $\lambda_1(G)$, pendant-vertex refinement in terms of pendant count $p$ and minimum non-pendant degree $\delta_1$, and sharpness comparison against the $(\Delta, \delta)$ bound.
- **Topological Index Bounds (Section 3)**: Sharp two-sided bounds, equality characterizations, and analytical sharpness comparisons relating $DSO(G)$ to $M_2(G)$, $R(G)$, $M_1(G)$, $GA(G)$, $H(G)$, $ISI(G)$, $Alb(G)$, $\sigma(G)$, $irr_t(G)$, $F(G)$, $HM(G)$, and $SO(G)$.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2607_20562` (`Papers/arxiv_2607_20562.lean`) | Root export module re-exporting all submodules below. |
| `Papers.arxiv_2607_20562.Indices` | Definitions of $DSO(G)$, $H(G)$, $irr_t(G)$; regular and biregular evaluations (including `SimpleGraph.degreeTopologicalIndex gaWeight`); Zagreb identities; Lemma `\ref{const}` (constant $d_u^2 + d_v^2$ characterization); concrete witnesses on $K_2$, $K_3$, and $K_{1,3}$. |
| `Papers.arxiv_2607_20562.StructuralBounds` | Theorem `\ref{Delta-delta}` ($(\Delta, \delta)$ bound), spread comparison remark, spectral bound corollary via $\lambda_1(G)$, Theorem `\ref{new:pendant}` (pendant-vertex bound), and sharpness remarks. |
| `Papers.arxiv_2607_20562.DegreeProductBounds` | Theorem `\ref{DSO-M2-Delta}`, Theorem `\ref{DSO-R}`, Theorem `\ref{DSO-M1}`, Lemma `\ref{edge}`, Theorem `\ref{M1new}`, Theorem `\ref{t3.6}`, Theorem `\ref{DSO-H-ISI-M1}`, and comparison remarks. |
| `Papers.arxiv_2607_20562.IrregularityBounds` | Lemma `\ref{newl}`, Theorem `\ref{new:Alb-upper}`, Theorem `\ref{alt}`, Theorem `\ref{thm:DSO-sigma}`, Theorem `\ref{new:irr-upper-implicit}`, and sharpness remarks. |
| `Papers.arxiv_2607_20562.SomborAndForgottenBounds` | Theorem `\ref{DSO-F}`, Theorem `\ref{strong}`, Corollary `\ref{weak}`, Proposition `\ref{DSO-SO-upper}`, and comparison remarks `\ref{rem:compare-B-C}`, `\ref{remn}`, and `\ref{rem:SO-F-HM-chain}`. |
