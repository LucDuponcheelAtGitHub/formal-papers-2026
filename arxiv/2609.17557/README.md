# An Improved Lower Bound for the Blowup Defective–Chromatic Separation Constant

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *An improved lower bound for the blowup defective chromatic separation constant*
- **Author(s)**: Guillaume Lecomte
- **Copyright**: Copyright © 2026 Guillaume Lecomte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17557 (`arXiv:2609.17557v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Mathematical Scope

This directory provides a `sorry`-free Lean 4 formalization of `arXiv:2609.17557v1` (`Cstar_11_10_vf.tex`, entrypoint `Papers/arxiv_2609_17557.lean`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, external pillar axioms, or `native_decide` calls.

All definitions, constructions, lemmas, theorems, explicit finite checks, and remarks in Sections 1–4 and Appendices A–B are formalized unconditionally on canonical `SimpleGraph`, strong-product (`⊠`), `d`-improper coloring (`SimpleGraph.improperChromaticNumber`), list-coloring (`SimpleGraph.HasListColoring`), and CNF (`Computability.CNFFormula`) types:

- **Main Theorem (Theorem 1 — `exists_graph_blowup_separation_eleven_tenths`)**: exhibits the explicit `40`-vertex, `327`-edge graph `W` (`witnessW` / `witnessWFin40`, `witnessWFin40_card_edgeFinset`) satisfying $\chi(W) = 11$ (`witnessWFin40_chromaticNumber_eq`) and $\chi^2(W \boxtimes K_3) = 10$ (`witnessWFin40_strongProd_improperChromaticNumber_eq`), establishing $C^\star \ge C_2 \ge 11/10$ in `ℝ≥0∞` (`eleven_div_ten_le_blowupDefectiveSeparationConst`) as well as the real-valued bound `eleven_div_ten_le_blowupSeparationConst_two_toReal` (`11 / 10 ≤ (blowupSeparationConst 2).toReal`, using `blowupSeparationConst_ne_top 2`) and `thirty_div_twenty_nine_lt_eleven_div_ten` (`30 / 29 < 11 / 10`).
- **Chromatic Number of `W` (Lemma 1 — `witnessW_chromaticNumber_eq`)**: derives $\chi(W) \ge 11$ from the general Norin–Steiner lift lower bound (`liftGraph_chromaticNumber_ge_of_not_hasListColoring`) and non-list-colourability of `(B, L)`, and $\chi(W) \le 11$ via `liftGraph_colorable_of_punctured_hasListColoring` applied to the Appendix B colouring `ψ` of `B - 0` (`punctured_hasListColoring_baseGraph`).
- **Defective Chromatic Number of `W ⊠ K_3` (Lemma 2 — `witnessW_strongProd_improperChromaticNumber_eq`)**: derives $\chi^2(W \boxtimes K_3) \le 10$ from the explicit `2`-defective colouring `liftGraph_strongProd_isImproperColoring` using size-`3` lists (`baseLists_card`) and colour-degree at most `2` (`baseLists_hasColorDegreeLe_two`), and $\chi^2(W \boxtimes K_3) \ge 10$ via the clique blowup embedding $K_{10} \boxtimes K_3 = K_{30} \hookrightarrow_g W \boxtimes K_3$.
- **Properties (i)–(ii) of `(B, L)` (`BaseInstance.lean`)**: verifies all `72` edges of `B`, size-`3` lists on `{0, ..., 9}`, colour-degree at most `2`, and proves non-list-colourability (`not_hasListColoring_baseGraph`) directly by structural analysis of its three `10`-vertex gadgets rather than relying on an external DRAT certificate.
- **CNF Encoding (Lemma 3 — `satisfiable_baseCNF_iff_hasListColoring`)**: constructs the `90`-variable, `120`-clause CNF formula `baseCNF` and proves it is satisfiable if and only if `(B, L)` is list-colourable (and hence unsatisfiable, `not_satisfiable_baseCNF`).
- **Colour Fusion and Improving-Pair Arithmetic (Remarks 1 & 3)**: proves unique colouring pullback and descent of non-list-colourability under colour-fusion maps (`unique_coloring_pullback_of_fusion`, `not_hasListColoring_of_fusion`) and characterizes the minimal improving $(q, \chi)$ pairs for $4 \le q \le 10$ (`improving_pairs_min_chi_iff`).

## Section-to-Module Mapping

| Paper section | Lean module | Main formalized results |
| :--- | :--- | :--- |
| §1–§3 (`liftGraph`, $C_d$, $C^\star$, Remark 1) | `Papers/arxiv_2609_17557/Defs.lean` | `HasColorDegreeLe`, `liftGraph`, `liftGraph_card_edgeFinset`, colour-fusion descent, general lift chromatic and defective-chromatic bounds, `blowupChromaticRatio`, `blowupSeparationConst`, `blowupDefectiveSeparationConst`, finiteness of `C_d` |
| §2, §3, Appendices A–B | `Papers/arxiv_2609_17557/BaseInstance.lean` | `baseGraph` (`72` edges), `baseLists` (size `3`), `baseLists_hasColorDegreeLe_two`, `not_hasListColoring_baseGraph`, `punctured_hasListColoring_baseGraph` |
| §4 (Lemma 3) | `Papers/arxiv_2609_17557/CNFEncoding.lean` | `listColorCNF`, `baseCNF` (`90` active variables, `120` clauses), `satisfiable_baseCNF_iff_hasListColoring`, `not_satisfiable_baseCNF` |
| §1 (Theorem 1) & §3 (Lemmas 1–2) | `Papers/arxiv_2609_17557/MainTheorem.lean` | `witnessW` (`40` vertices, `327` edges), `witnessWFin40`, `witnessWFin40_card_edgeFinset`, `witnessWFin40_chromaticNumber_eq`, `witnessWFin40_strongProd_improperChromaticNumber_eq`, `exists_graph_blowup_separation_eleven_tenths`, `eleven_div_ten_le_blowupDefectiveSeparationConst`, `eleven_div_ten_le_blowupSeparationConst_two_toReal`, `thirty_div_twenty_nine_lt_eleven_div_ten` |
| §3 (Remark 3) | `Papers/arxiv_2609_17557/MainTheorem.lean` | `improving_pairs_min_chi_iff` |
| Entrypoint | `Papers/arxiv_2609_17557.lean` | Public umbrella importing all paper modules |
