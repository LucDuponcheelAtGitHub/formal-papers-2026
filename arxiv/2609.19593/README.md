# Condorcet-Type Properties of the Linear Ordering Problem with Ties (`arXiv:2609.19593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *"Condorcet-type properties of the linear ordering problem with ties"* by
Daichi Kawashima and Noriyoshi Sukegawa (`arXiv:2609.19593v1`).

## Formalization Notes

- **Title**: *Condorcet-type properties of the linear ordering problem with ties*
- **Author(s)**: Daichi Kawashima, Noriyoshi Sukegawa
- **Formalized Version**: `arXiv:2609.19593v1`

None.

## Source & Attribution

- **Title**: *Condorcet-type properties of the linear ordering problem with ties*
- **Author(s)**: Daichi Kawashima, Noriyoshi Sukegawa
- **Copyright**: Copyright © 2026 Daichi Kawashima, Noriyoshi Sukegawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19593 (`arXiv:2609.19593v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, observations, propositions, lemmas, claims, theorems,
corollaries, and examples from `arXiv:2609.19593v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with all declarations placed in
`namespace Papers.arxiv_2609_19593`:

1. **Rank aggregation, Kendall tau / Kemeny–Snell distances, and linear ordering problems (Section 2)**:
   - Strict rankings $\pi : V \to [n]$ (`StrictRanking`), Kendall tau distance $d_{\mathrm{K}}$
     (`kendallTauDist`), the Kemeny problem (`kpObjective`, `IsKemenyRanking`), the linear ordering
     problem (`LOPWeights`, `lopObjective`, `IsOptimalLOP`), and the identity
     $f^{\texttt{KP}}_\Pi(\pi) + f^{\texttt{LOP}}_W(\pi) = |\Pi| |\mathcal{U}|$
     (`kpObjective_add_lopObjective_eq`, `isKemenyRanking_iff_isOptimalLOP`).
   - Condorcet winners (`IsCondorcetWinner`), majority and strict majority graphs $G_W$ and $G_W^+$
     (`majorityGraph`, `strictMajorityGraph`), semicompleteness (`isSemicomplete_majorityGraph`),
     and the hierarchy of Condorcet criteria for `LOP`: the strong Condorcet criterion
     (`scc_lop`, Proposition 3), the extended Condorcet criterion (`xcc_lop`, Proposition 2), the
     Condorcet criterion (`cc_lop`, Proposition 1), and the 5-candidate separation instance from
     Figure 2 (`fig2Weights`).
   - Rankings with ties $\pi : V \to [p]$ ($p \le n$, `RankingWithTies`), Kemeny–Snell distance
     $d_{\mathrm{KS}}$ (`kemenySnellDist`), the Kemeny problem with ties (`kptObjective`,
     `IsKemenyRankingWithTies`), the linear ordering problem with ties (`LOPTWeights`,
     `loptObjective`, `IsOptimalLOPT`), the identity
     $f^{\texttt{KPT}}_\Pi(\pi) + f^{\texttt{LOPT}}_W(\pi) = |\Pi| |\mathcal{U}|$
     (`kptObjective_add_loptObjective_eq`, `isKemenyRankingWithTies_iff_isOptimalLOPT`), weight
     normalization (`LOPTWeights.IsNormalized`, `LOPTWeights.normalize`,
     `isOptimalLOPT_normalize_iff`, Observation 1), the extended majority graph $H_W = (V, B_W)$
     (`extendedMajorityGraph`, Definition 3), and tie-dominant strongly connected components
     (`IsTieDominant`).
2. **Unicycle-free digraphs, parsimonious extensions, and the `WUCF` reformulation (Section 4 & Appendix A)**:
   - Unicycles and unicycle-free directed graphs (`IsUnicycle`, `IsUnicycleFree`, Definition 4),
     linear and parsimonious extensions (`IsLinearExtension`, `IsParsimoniousExtension`,
     Definition 5), the equivalence between unicycle-freeness and existence of a parsimonious
     extension (`exists_isParsimoniousExtension_iff_isUnicycleFree`, Observation 2 and Appendix A),
     and the 3-candidate examples from Figure 4 (`fig4aDigraph`, `fig4bDigraph`, `fig4cDigraph`).
   - Feasible arc sets (`IsFeasibleArcSet`, Definition 6), the weighted unicycle-free graph problem
     `WUCF` (`wucfObjective`, `IsOptimalWUCF`, Definition 7), associated arc sets $F_\pi$
     (`arcSetOfRanking`), and the equivalence between `LOPT(W)` and `WUCF(H_W, W)`
     (`loptObjective_eq_wucfObjective`, `wucfObjective_eq_loptObjective`,
     `isOptimalLOPT_iff_isOptimalWUCF`, `isOptimalLOPT_of_isOptimalWUCF`, Lemma 1).
3. **Non-strict strong Condorcet criterion, tie property, and component structure (Sections 3 & 5)**:
   - Inter-component arc structure in optimal `WUCF` solutions
     (`intercomponent_arcs_of_isOptimalWUCF`, Claim 1) and the non-strict strong Condorcet
     criterion (`nscc_strict_of_isOptimalLOPT`, Theorem 1).
   - Tie-dominant component symmetry in optimal `WUCF` solutions
     (`exists_isOptimalWUCF_ties_tieDominant`, `adj_and_adj_of_isOptimalWUCF_of_tie_strict`,
     Claim 2) and the tie property for optimal `LOPT` solutions
     (`exists_isOptimalLOPT_ties_tieDominant`, `tied_of_isOptimalLOPT_of_tie_strict`, Theorem 2).
   - Component ordering structure (`exists_isOptimalLOPT_component_structure`,
     `exists_isOptimalLOPT_component_structure_directedPath`, Corollary 1) and the 4-candidate
     instance from Example 1, Table 1, and Figure 3 (`ex1Weights`, `ex1RankingTied`,
     `ex1RankingStrictCD`, with optimal objective value $17$).

## Section-to-Module Mapping

| Paper Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1, 2.3, 2.4 | `Papers/arxiv_2609_19593/Preliminaries.lean` | `StrictRanking`, `kendallTauDist`, `LOPWeights`, `lopObjective`, `kpObjective_add_lopObjective_eq`, `RankingWithTies`, `kemenySnellDist`, `LOPTWeights`, `loptObjective`, `kptObjective_add_loptObjective_eq`, `LOPTWeights.normalize`, `extendedMajorityGraph`, `IsTieDominant` |
| Section 2.2 | `Papers/arxiv_2609_19593/CondorcetLOP.lean` | `IsCondorcetWinner`, `majorityGraph`, `strictMajorityGraph`, `isSemicomplete_majorityGraph`, `scc_lop`, `xcc_lop`, `cc_lop`, `fig2Weights` |
| Section 4 & Appendix A | `Papers/arxiv_2609_19593/GraphFormulation.lean` | `IsUnicycle`, `IsUnicycleFree`, `IsLinearExtension`, `IsParsimoniousExtension`, `exists_isParsimoniousExtension_iff_isUnicycleFree`, `IsFeasibleArcSet`, `wucfObjective`, `IsOptimalWUCF`, `arcSetOfRanking`, `loptObjective_eq_wucfObjective`, `wucfObjective_eq_loptObjective`, `isOptimalLOPT_iff_isOptimalWUCF` |
| Sections 3 & 5 | `Papers/arxiv_2609_19593/MainResults.lean` | `intercomponent_arcs_of_isOptimalWUCF`, `nscc_strict_of_isOptimalLOPT`, `exists_isOptimalWUCF_ties_tieDominant`, `adj_and_adj_of_isOptimalWUCF_of_tie_strict`, `exists_isOptimalLOPT_ties_tieDominant`, `tied_of_isOptimalLOPT_of_tie_strict`, `exists_isOptimalLOPT_component_structure`, `ex1Weights`, `isOptimalLOPT_ex1Weights_ex1RankingTied`, `isOptimalLOPT_ex1Weights_ex1RankingStrictCD` |
| Umbrella | `Papers/arxiv_2609_19593.lean` | Re-exports all modules of `Papers.arxiv_2609_19593` |
