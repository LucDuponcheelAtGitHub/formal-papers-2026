# On Identifying Codes on Oriented Graphs (`arXiv:2608.26593v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Soura Sena Das and Sagnik Sen, *"On identifying codes on oriented graphs"* (`arXiv:2608.26593v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Main Results

This formalization covers every definition, structural claim, polynomial-time algorithm, polynomial-time many-one reduction, and complexity theorem in `arXiv:2608.26593v1` (Sections 1–2; see `## Formalization Notes` for a minor vertex-count overcount in Theorem 2.4):

1. **Problem Formulation & $\mathrm{NP}$ Membership** (`Defs.lean`):
   - Undirected identifying sets $N[v] \cap C$ and undirected identifying codes (`SimpleGraph.identifyingSet` and `SimpleGraph.IsIdentifyingCode` from `PaperLib.Combinatorics.SimpleGraph.IdentifyingCode.Basic`), closed out-neighborhoods $N^+[u]$ (`Digraph.closedOutNeighborhood`), oriented identifiers $I(u) = N^+[u] \cap C$ (`orientedIdentifier`), digraph identifying codes (`IsDigraphIdCode`), oriented identifying codes (`IsOrientedIdCode`), and non-empty codes (`IsCode`).
   - Canonical finite decision instances `IdCodeInstance` (`numVerts`, `graph : SimpleGraph (Fin numVerts)`, `code : Finset (Fin numVerts)`), binary list encoding `encodeIdCodeInstance`, parametric decision languages `fIdCodeLanguage` ($\mathcal{F}$-\textsc{Id-Code}, enforcing non-empty code `IsCode I.codeSet`) and `regularIdCodeLanguage d` ($\mathcal{F}_d$-\textsc{Id-Code}), and polynomial-time orientation-certificate verification establishing `isOrientedIdCodeLanguage_inNP` and `regularIdCodeLanguage_inNP`.
2. **Tractability for $d \le 1$ — Theorem 2.1** (`PolyTimeRegular.lean`, `PolyTimeDeciders.lean`):
   - Polynomial-time decidability of $\mathcal{F}_0$-\textsc{Id-Code} (`regularIdCodeLanguage_zero_inP`).
   - Exact matching characterization of $\mathcal{F}_1$-\textsc{Id-Code} via pruned non-codeword candidate sets $P(v)$ and auxiliary bipartite graph $H$, together with a deterministic polynomial-time augmenting-path decider establishing `regularIdCodeLanguage_one_inP`.
3. **$\mathrm{NP}$-Completeness of $(3,4)$-SAT** (`ThreeFourSAT.lean`):
   - $(3,4)$-SAT predicates (`IsThreeFourSAT`), polynomial-time recognition (`computableInPolyTime_isThreeFourSAT`), uniform Tovey variable-splitting reduction (`toThreeFourSAT`), and `threeFourSATLanguage_isNPComplete` (Tovey 1984).
4. **$\mathrm{NP}$-Completeness for $d = 2$ and $\mathcal{B}_2$ — Theorem 2.2 & Corollary 2.3** (`TwoRegularCycles.lean`, `TwoRegularGadget.lean`, `Hardness.lean`):
   - $24$-cycle/$8$-block combinatorics and gadget construction $(G_\phi, C_\phi)$ (`TwoRegularCycles.lean`).
   - Claim 1 source/sink alternation and identifier census (`claim_one_a_source_or_sink`, `claim_one_b_twelve_sources_and_sinks`, `claim_one_c_alternating_orientation`), forward and backward satisfiability equivalence (`isOrientedIdCode_twoRegularIdCodeOf_iff`), and polynomial-time computability (`computableInPolyTime_twoRegularIdCodeOf`), proving `regularIdCodeLanguage_two_isNPComplete` (Theorem 2.2) and `bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete` (Corollary 2.3) (`TwoRegularGadget.lean`, `Hardness.lean`).
5. **$\mathrm{NP}$-Completeness for $d \ge 3$ — Theorem 2.4** (`AgentReduction.lean`, `Hardness.lean`):
   - Agent gadget $Y$ (`agentLocalAdj`) built from $K_{d+1} - e$ with $2^{d-1} - 1$ base-adjacent vertices and two $2^{d-1}$ pivot-plus-base sets, degree-boosting construction $(G^*, C^*)$ (`agentBoost`), forward and backward equivalence (`isOrientedIdCode_agentBoost_iff`), exact vertex count bound (`numVerts_agentBoost_lt_paperDisplayBound`), polynomial-time computability (`computableInPolyTime_agentBoost`), and `regularIdCodeLanguage_isNPComplete_of_three_le`.
6. **Complete Complexity Dichotomy — Theorem 1.2** (`Dichotomy.lean`):
   - `regularIdCodeLanguage_dichotomy`: for every $d \ge 0$, `regularIdCodeLanguage d` is in $\mathrm{P}$ when $d \le 1$ and $\mathrm{NP}$-complete when $d \ge 2$, together with universal non-vacuity `exists_mem_and_not_mem_regularIdCodeLanguage`.
7. **Consequence Families** (`PartialTwoTree.lean`, `PartialTwoTreeNP.lean`, `ConsequenceFamilies.lean`):
   - $\mathrm{NP}$-completeness (`InNP` and `IsNPComplete`) and non-vacuity of $\mathcal{F}$-\textsc{Id-Code} when $\mathcal{F}$ is the family of bipartite graphs (`bipartiteCodeIdCodeLanguage`), outerplanar graphs (`outerplanarCodeIdCodeLanguage`), partial $2$-trees (`partialTwoTreeCodeIdCodeLanguage`), planar graphs (`planarCodeIdCodeLanguage`), or graphs of maximum degree at most $\Delta$ for every $\Delta \ge 2$ (`maxDegLeCodeIdCodeLanguage Δ`).

## Section-to-Module Map

| Source Section (`IsIDCode_v5__1_.tex`) | Lean Module(s) | Key Theorems |
|:--- |:--- |:--- |
| Section 1 (Problem $\mathcal{F}$-\textsc{Id-Code}, lines 133--170) | `Papers/arxiv_2608_26593/Defs.lean` | `IsOrientedIdCode`, `IsCode`, `IdCodeInstance`, `fIdCodeLanguage`, `regularIdCodeLanguage` |
| Section 1 (Theorem 1.2, lines 213--215; Section 2, line 684) | `Papers/arxiv_2608_26593/Dichotomy.lean` | `regularIdCodeLanguage_dichotomy`, `regularIdCodeLanguage_inP_of_le_one` |
| Section 1 (Consequence families, lines 217--219) | `Papers/arxiv_2608_26593/PartialTwoTree.lean`, `PartialTwoTreeNP.lean`, `ConsequenceFamilies.lean` | `bipartiteCodeIdCodeLanguage_isNPComplete`, `outerplanarCodeIdCodeLanguage_isNPComplete`, `partialTwoTreeCodeIdCodeLanguage_isNPComplete`, `planarCodeIdCodeLanguage_isNPComplete`, `maxDegLeCodeIdCodeLanguage_isNPComplete` |
| Section 2 ($d = 0$ and Theorem 2.1, lines 233--303) | `Papers/arxiv_2608_26593/PolyTimeRegular.lean`, `PolyTimeDeciders.lean` | `regularIdCodeLanguage_zero_inP`, `regularIdCodeLanguage_one_inP` |
| Section 2 ($(3,4)$-SAT background, lines 305--306) | `Papers/arxiv_2608_26593/ThreeFourSAT.lean` | `threeFourSATLanguage_isNPComplete` |
| Section 2 ($\mathrm{NP}$ membership, line 309) | `Papers/arxiv_2608_26593/Defs.lean` | `isOrientedIdCodeLanguage_inNP`, `regularIdCodeLanguage_inNP` |
| Section 2 (Theorem 2.2, lines 313--537) | `Papers/arxiv_2608_26593/TwoRegularCycles.lean`, `TwoRegularGadget.lean`, `Hardness.lean` | `isOrientedIdCode_twoRegularIdCodeOf_iff`, `regularIdCodeLanguage_two_isNPComplete` |
| Section 2 (Corollary 2.3, lines 544--550) | `Papers/arxiv_2608_26593/Hardness.lean` | `bipartiteTwoRegularEvenIdCodeLanguage_isNPComplete` |
| Section 2 (Theorem 2.4, lines 552--681) | `Papers/arxiv_2608_26593/AgentReduction.lean`, `Hardness.lean` | `isOrientedIdCode_agentBoost_iff`, `regularIdCodeLanguage_isNPComplete_of_three_le` |

## Formalization Notes

### 1. Theorem 2.4 Vertex-Count Formula in `G^*` (Minor Repairable Discrepancy)

- **Source location**: `IsIDCode_v5__1_.tex`, lines 665--666
  (`arXiv:2608.26593v1`, Proof of Theorem 2.4, *"Counting the number of vertices of $G^*$"*).
- **Note**: Earlier in the same proof (lines 572 and 618--622), each agent $Y$ is
  constructed from $2$ pivots, $d - 1$ base vertices, and
  $$(2^{d-1} - 1) + 2^{d-1} + 2^{d-1} = 2^{d+1} - 2^{d-1} - 1 = 3 \cdot 2^{d-1} - 1$$
  non-codeword vertices, giving $d + 3 \cdot 2^{d-1}$ vertices per agent. At lines 665--666,
  the text instead writes $2(2^d - 1)$ non-codeword vertices per agent and states the total
  vertex count of $G^*$ as
  $$n + \frac{(d - 2)k}{2}\bigl(2 + (d - 1) + 2(2^d - 1)\bigr).$$
  Since $2(2^d - 1) = 4 \cdot 2^{d-1} - 2 > 3 \cdot 2^{d-1} - 1$ for every $d \ge 2$ (for example,
  when $d = 3$, each agent has $11$ non-codewords and $15$ vertices rather than $14$ non-codewords
  and $18$ vertices), the printed display strictly overcounts $|V(G^*)|$ whenever $d \ge 3$ and
  $k \ge 2$, while remaining a valid linear $O(n)$ upper bound so Theorem 2.4 itself holds
  unchanged.
- **Formalization & Repair**:
  - `Papers.arxiv_2608_26593.agentNonCodeCount_lt_two_mul_two_pow_sub_one`,
    `Papers.arxiv_2608_26593.agentVertCount_lt_paperDisplayBound`,
    `Papers.arxiv_2608_26593.numVerts_agentBoost_le_paperDisplayBound`, and
    `Papers.arxiv_2608_26593.numVerts_agentBoost_lt_paperDisplayBound` in
    `Papers/arxiv_2608_26593/AgentReduction.lean` formalize the exact counts and strict upper
    bound against the printed display.
  - `Papers.arxiv_2608_26593.agentBoost_paperDisplayBound_ne` in
    `Papers/arxiv_2608_26593/Hardness.lean` provides a concrete counterexample on the valid
    $\mathcal{B}_2$ instance `twoRegularIdCodeOf satWitnessThreeFourSAT` at $d = 3$.

## Source & Attribution

- **Title**: *On identifying codes on oriented graphs*
- **Author(s)**: Soura Sena Das, Sagnik Sen
- **Copyright**: Copyright © 2026 Soura Sena Das, Sagnik Sen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.26593 (`arXiv:2608.26593v1`); arXiv cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
