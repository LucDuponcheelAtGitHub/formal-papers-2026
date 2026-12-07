# Non-Isomorphic Graphs Have Distinct Vertex-Ramsey Classes (`arXiv:2610.03704v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Maria Axenovich and Patrick Schmitteckert, *"Non-isomorphic graphs have distinct vertex-Ramsey classes"* (`Vertex-Ramsey-ArXiv-v1.tex`, `arXiv:2610.03704v1`), proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-isomorphic graphs have distinct vertex-Ramsey classes*
- **Author(s)**: Maria Axenovich, Patrick Schmitteckert
- **Copyright**: Copyright © 2026 Maria Axenovich, Patrick Schmitteckert (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03704 (`arXiv:2610.03704v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Main Results

All declarations live in `namespace Papers.arxiv_2610_03704` over canonical `SimpleGraph` and `Hypergraph` structures (`Mathlib`, `TauCeti`, and `PaperLib`), assuming finite nonempty simple graphs (`[Finite W] [Nonempty W]`) in accordance with the standing conventions of Sections 1–2 of the paper (`|H|`, `‖H‖`, `α(H)`, `β(H)`):

- **[`Papers/arxiv_2610_03704/Defs.lean`](Papers/arxiv_2610_03704/Defs.lean)** (Sections 1–2):
  - `vertexRamseyClass`, `inducedVertexRamseyClass`, `finiteVertexRamseyClass`, `finiteInducedVertexRamseyClass`, `forbClass`: `k`-color vertex-Ramsey classes `ℛ^k(H)`, induced vertex-Ramsey classes `ℛ_{ind}^k(H)`, and forbidden induced subgraph classes `Forb(H)` in universe `u`.
  - `HasRamseyRepetitionProperty`: the Ramsey repetition property under `q`-fold disjoint unions.
  - `iso_of_isContained_of_isContained`, `iso_of_isIndContained_of_isIndContained`, `connected_compl_of_not_connected`, and `k = 1` / `K₁` reduction lemmas.
- **[`Papers/arxiv_2610_03704/HypergraphConstruction.lean`](Papers/arxiv_2610_03704/HypergraphConstruction.lean)** (Section 2, Construction 1, and Section 3):
  - `hypergraphCopyGraph`, `edgeEmbedding`, `isInducedVertexRamsey_hypergraphCopyGraph`: Construction 1 (`G(H, q, k)`) placing induced copies of `H` onto the hyperedges of a high-girth non-`k`-colorable `|H|`-uniform hypergraph.
  - `cliqueNum_hypergraphCopyGraph_eq`, `exists_fin_isInducedVertexRamsey_indepNum_eq`: clique-number preservation at girth at least `4` and existence of finite nonempty `G ∈ ℛ_{ind}^k(H)` with `α(G) = α(H)` via complementation.
  - `not_isContained_hypergraphCopyGraph_of_isBlock`, `exists_fin_isInducedVertexRamsey_and_not_isContained_of_blockOrder_lt`: block-avoidance in `G(H, ‖B‖ + 2, k)` when `B` is a finite nonempty-edge block not contained in `H`.
- **[`Papers/arxiv_2610_03704/RamseyRepetition.lean`](Papers/arxiv_2610_03704/RamseyRepetition.lean)** (Section 2, Lemma 2.1):
  - `hasRamseyRepetitionProperty_iff_connected`: for every `k ≥ 1`, a finite nonempty simple graph `H` has the Ramsey repetition property if and only if `H` is connected.
  - `exists_fin_inducedVertexRamsey_ne_of_connected_xor`: separation of `ℛ_{ind}^k(H₁)` and `ℛ_{ind}^k(H₂)` whenever `H₁` and `H₂` differ in connectivity.
- **[`Papers/arxiv_2610_03704/NonInducedSeparation.lean`](Papers/arxiv_2610_03704/NonInducedSeparation.lean)** (Section 1 Theorem 1.1, part 1, and Section 3):
  - `exists_fin_vertexRamsey_ne`, `vertexRamseyClass_ne`: for every `k ≥ 1` and any non-isomorphic finite nonempty graphs `H₁` and `H₂`, `ℛ^k(H₁) ≠ ℛ^k(H₂)` (already on finite nonempty graphs), constructed via `K_{k(n - 1) + 1}` when `|H₁| ≠ |H₂|` and `H₂ ∨ K_{(k - 1)(n - 1)}` when `|H₁| = |H₂| = n` and `H₁ ⊈ H₂`.
- **[`Papers/arxiv_2610_03704/InducedSeparation.lean`](Papers/arxiv_2610_03704/InducedSeparation.lean)** (Section 1 Theorem 1.1, part 2, Section 3, and Figure 1):
  - `iteratedAttachmentVertex`, `iteratedAttachmentGraph`: recursive attachment graphs `A_r` (`A₁ = H₂`, attaching disjoint copies of `A_{r-1}` to every induced copy `φ(F)` of `F = H₂ - I` and every `u ∈ I`).
  - `exists_fin_inducedVertexRamsey_ne_of_connected`: separation of `ℛ_{ind}^k(H₁)` and `ℛ_{ind}^k(H₂)` for non-isomorphic finite nonempty connected graphs (`k ≥ 2`).
- **[`Papers/arxiv_2610_03704/MainTheorem.lean`](Papers/arxiv_2610_03704/MainTheorem.lean)** (Section 1, Theorem 1.1):
  - `nonIsomorphic_distinct_vertexRamseyClasses`: unified proof that for any non-isomorphic finite nonempty simple graphs `H₁` and `H₂` and any `k ≥ 1`, both `ℛ^k(H₁) ≠ ℛ^k(H₂)` and `ℛ_{ind}^k(H₁) ≠ ℛ_{ind}^k(H₂)` (as well as their finite subclasses).

## Formalization Notes

- **Target revision**: This formalization matches `Vertex-Ramsey-ArXiv-v1.tex` (`arXiv:2610.03704v1`, Section 1 Theorem 1.1 and Section 2 Lemma 2.1).
- **Standing graph conventions**: In accordance with Sections 1–2 of `Vertex-Ramsey-ArXiv-v1.tex` (where all graphs have at least one vertex and finite invariants `|H|`, `‖H‖`, `α(H)`, `β(H)` are used throughout), the main results are stated for finite nonempty simple graphs (`[Finite W] [Nonempty W]`).
- **Scope of instances**: The `Fintype`, `Finite`, and `Nonempty` instances for the recursive vertex family `iteratedAttachmentVertex` in `Papers/arxiv_2610_03704/InducedSeparation.lean` are declared as `scoped instance` inside `namespace Papers.arxiv_2610_03704`.
