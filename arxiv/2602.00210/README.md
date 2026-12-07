# Formalization of *"A Cayley theorem for posets"* (`arXiv:2602.00210v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ivan Chajda and Helmut Länger, *"A Cayley theorem for posets"* (`arXiv:2602.00210v1`).

## Source & Attribution

- **Title**: *A Cayley theorem for posets*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2026 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00210 (`arXiv:2602.00210v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers the entire mathematical content of `arXiv:2602.00210v1`, including the subset domination relation on $2^P$, the partial order on the set $A(\mathbf P)$ of antichains (Lemma 1), maximal elements under the Ascending Chain Condition, lower cones $L(a, b)$, the Cayley map $f_a(x) = \Max L(a, x)$, the main order-embedding theorem (Theorem 1), the specialization to lattices (Remark 4), and both worked examples with all five Hasse diagrams and function tables (Examples 3 and 5).

## Module Map

| Module | Source Reference (`Cha_Lae_Cayley.tex`, `arXiv:2602.00210v1`) | Main Formalized Results |
| :--- | :--- | :--- |
| `Papers/arxiv_2602_00210.lean` | Full paper | Public umbrella re-exporting all modules |
| `Papers/arxiv_2602_00210/AntichainOrder.lean` | Lines 87–110, Lemma 1 | `setDomination`, `antisymm_setDomination_iff_isAntichain_univ`, `antichain_le_antisymm`, `maxElements`, `exists_mem_maxElements_ge`, `lowerCone`, `cayleyMap` |
| `Papers/arxiv_2602_00210/CayleyEmbedding.lean` | Theorem 1, Remark 4 | `le_iff_cayleyMap_le`, `cayleyEmbedding`, `cayleyRangeIso`, `cayleyMap_eq_singleton_inf`, `rangeCayleyMapLattice`, `exists_lattice_antichain_iff_pi` |
| `Papers/arxiv_2602_00210/ExampleSixPoset.lean` | Example 3 (Figures 1–3) | `SixPoset`, `not_exists_lattice_sixPoset`, `sixPoset_cayleyMap_table`, `sixPosetRangeIso`, `natCard_antichain_sixPoset`, `sixPoset_antichain_hasse` |
| `Papers/arxiv_2602_00210/ExampleM3.lean` | Example 5 (Figures 4–5) | `M3Poset`, `natCard_antichain_m3`, `m3_antichain_hasse`, `m3_cayleyMap_table`, `cayleyMap_m3A_sup_m3B_ne`, `not_exists_latticeHom_cayleyMap_m3` |
