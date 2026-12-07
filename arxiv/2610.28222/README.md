# Secure Domination in Odd-order Sierpiński Graphs (`arXiv:2610.28222v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Secure Domination in Odd-order Sierpinski Graphs*
(`Sierpinski_graph_odd_k.tex`, `arXiv:2610.28222v1`) by
Qingcheng Zeng, Yumei Xue, Cheng Zeng, and Dehui Wang.

## Source & Attribution

- **Title**: *Secure Domination in Odd-order Sierpinski Graphs*
- **Author(s)**: Qingcheng Zeng, Yumei Xue, Cheng Zeng, Dehui Wang
- **Copyright**: Copyright © 2026 Qingcheng Zeng, Yumei Xue, Cheng Zeng, Dehui Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28222 (`arXiv:2610.28222v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and the final
strict-gap remark in `Sierpinski_graph_odd_k.tex`
(`arXiv:2610.28222v1`)—including every cited background result (Theorem 1, Lemma 6, Lemma 8,
Lemma 9, Lemma 10)—are formalized and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero extra axioms, and zero
conditional conjecture assumptions. All results in `Papers/arxiv_2610_28222/` live inside
`namespace Papers.arxiv_2610_28222`.

## Formalization Notes

None. All compiled definitions, lemmas, propositions, theorems, corollaries, and the final remark
in `Sierpinski_graph_odd_k.tex` (`arXiv:2610.28222v1`) are
formalized faithfully as stated under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). Figure 1 (`fig1.pdf`) depicts $S_5^2$ with extreme
vertices $11, 22, 33, 44, 55$ of degree $4$, non-extreme vertices $ij$ ($i \neq j$) of degree $5$,
and unique bridging edges $ij - ji$ matching `Defs.lean` and
`PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.TerminalClique`.

## Shared Library Foundations

General graph-theoretic and Sierpiński-graph structures and theorems used by the formalization reside
in paper-independent `PaperLib` modules on canonical `Mathlib.Combinatorics.SimpleGraph` and
`Mathlib.Combinatorics.Graph` carriers:

- [`PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph.lean) and [`PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/Complete.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/Complete.lean):
  Generalized and classical Sierpiński graphs `SimpleGraph.sierpinskiGraph`, extreme vertices
  `SimpleGraph.sierpinskiExtreme` and `SimpleGraph.sierpinskiExtremeSet`, prefix–suffix block
  decomposition (`SimpleGraph.sierpinskiPrefix`, `SimpleGraph.sierpinskiSuffix`,
  `SimpleGraph.sierpinskiJoin`, `SimpleGraph.sierpinskiBlock`, `SimpleGraph.sierpinskiBlockIso`,
  `SimpleGraph.sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne`), connectivity
  (`SimpleGraph.connected_sierpinskiGraph_top`), vertex degrees
  (`SimpleGraph.degree_sierpinskiExtreme`,
  `SimpleGraph.degree_sierpinskiGraph_top_of_notMem_sierpinskiExtremeSet`), and Hamiltonicity
  (`SimpleGraph.isHamiltonian_sierpinskiGraph_top`).
- [`PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/TerminalClique.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/TerminalClique.lean):
  `Fin.snoc` adjacency (`SimpleGraph.sierpinskiGraph_top_succ_adj_snoc_iff`), terminal cliques
  `SimpleGraph.sierpinskiTerminalClique`, bridging endpoints `SimpleGraph.sierpinskiBridgeEndpoint`,
  and unique external neighbors `SimpleGraph.sierpinskiOutNeighbor`.
- [`PaperLib/Combinatorics/Domination/Packing.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Domination/Packing.lean), [`PaperLib/Combinatorics/Domination/PerfectCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Domination/PerfectCode.lean), and [`PaperLib/Combinatorics/Domination/PerfectDomination.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/Domination/PerfectDomination.lean):
  Closed-neighborhood `2`-packings (`SimpleGraph.IsTwoPacking`) and `1`-perfect codes
  (`SimpleGraph.IsPerfectCode`).
- [`PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/PerfectCode.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SierpinskiGraph/PerfectCode.lean):
  Recursive `1`-perfect codes and closed-neighborhood `2`-packings
  (`SimpleGraph.sierpinskiOddPerfectCode`, `SimpleGraph.sierpinskiOddInnerCode`,
  `SimpleGraph.sierpinskiEvenAlmostCode`, `SimpleGraph.sierpinskiEvenFullCode`), existence
  (`SimpleGraph.exists_isPerfectCode_sierpinskiGraph_top_of_odd`,
  `SimpleGraph.exists_isTwoPacking_sierpinskiGraph_top_of_even`), and exact code cardinalities.
- [`PaperLib/Combinatorics/SimpleGraph/SecureDomination.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/SecureDomination.lean):
  Brigham–Dutton–Hedetniemi attacks, defenses, secure sets (`SimpleGraph.IsSecureSet`), secure
  dominating sets (`SimpleGraph.IsSecureDominatingSet`), `SimpleGraph.securityNumber`,
  `SimpleGraph.secureDominationNumber`, the subset characterization
  `SimpleGraph.isSecureSet_iff_forall_nonempty_subset`, the half-order bound
  `SimpleGraph.ceil_half_card_le_secureDominationNumber`, and complete-graph evaluations
  (`SimpleGraph.securityNumber_top`, `SimpleGraph.secureDominationNumber_top`).
- [`PaperLib/Combinatorics/GraphFactor/TwoFactorDecomposition.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/GraphFactor/TwoFactorDecomposition.lean):
  Multigraph $2$-factors (`Graph.IsTwoFactor`), $2$-factorizations (`Graph.IsTwoFactorization`),
  union-restriction degree preservation, and Petersen's $2$-factor decomposition theorem
  (`Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`).

## Module Map

- [`../arxiv_2610_28222.lean`](Papers/arxiv_2610_28222/): Root module exporting all paper submodules.
- [`Defs.lean`](Papers/arxiv_2610_28222/Defs.lean): Bindings for Sierpiński graphs $S_k^n$ (`sierpinskiGraph`),
  connectivity, extreme vertices (`extremeVertex`, `IsExtremeVertex`), vertex degrees, terminal
  cliques (`terminalClique`), and bridging edges (`bridgeEndpoint`, `outNeighbor`) on canonical
  `PaperLib` Sierpiński carriers.
- [`LocalInequalities.lean`](Papers/arxiv_2610_28222/LocalInequalities.lean): Section 2 terminal-clique invariants
  (`cliqueCount`, `freeCliques`, `adjFreeCount`, `outUnselectedSet`, `cliqueCapacity`,
  `minOccBridgeSet`, `cliqueExcess`, `totalExcess`), necessary conditions (`lem_empty`,
  `lem_minocc`, `lem_minmin`, `lem_capacity`, `lem_excess`), sufficient conditions
  (`prop_suff_high`, `prop_suff_low`), and `lem_half`.
- [`SierpinskiCodes.lean`](Papers/arxiv_2610_28222/SierpinskiCodes.lean): $1$-codes (`IsOneCode`), $1$-perfect codes
  (`IsOnePerfectCode`), recursive code families (`oddPerfectCode`, `oddInnerCode`,
  `evenAlmostCode`, `evenFullCode`), existence (`lem_codes`), and cardinalities (`cor_code_size`)
  on `SimpleGraph.IsTwoPacking`, `SimpleGraph.IsPerfectCode`, and `SierpinskiGraph.PerfectCode`.
- [`MenonBaseline.lean`](Papers/arxiv_2610_28222/MenonBaseline.lean): Proofs of all four parts of Menon–Chithra–Savitha
  (`thm_known_menon_securityNumber`, `thm_known_menon_even`, `thm_known_menon_two_odd`,
  `thm_known_menon_one`, bundled as `thm_known_menon`).
- [`OrderThreeCase.lean`](Papers/arxiv_2610_28222/OrderThreeCase.lean): Degree-prescribed spanning subgraphs of $K_k$
  (`lem_regular`), exact value $\gamma_s(S_k^3) = (k^3 + 1)/2$ for odd $k \ge 3$ (`thm_n3`), and
  extreme-vertex avoidance for $k \equiv 3 \pmod 4$ (`cor_n3_noextreme`).
- [`AlphabetThreeCase.lean`](Papers/arxiv_2610_28222/AlphabetThreeCase.lean): Hamiltonicity of $S_3^m$ (`lem_ham`) and
  exact value $\gamma_s(S_3^n) = (3^n + 1)/2$ (`thm_k3`).
- [`OddKMod4Eq1.lean`](Papers/arxiv_2610_28222/OddKMod4Eq1.lean): Petersen's $2$-factorization recall (`lem_petersen`) and
  exact value $\gamma_s(S_k^n) = (k^n + 1)/2$ for $k \equiv 1 \pmod 4$ with $k \ge 5$ and $n \ge 3$
  (`thm_k1`).
- [`OddKMod4Eq3Lower.lean`](Papers/arxiv_2610_28222/OddKMod4Eq3Lower.lean): Directed-arc counting (`lem_direction_count`),
  block-excess bounds (`lem_U_excess`, `lem_Z_excess`), and lower bound
  $\gamma_s(S_k^n) \ge (k^n + k^{n-3})/2$ for $k \equiv 3 \pmod 4$, $k \ge 7$, $n \ge 3$
  (`thm_k3mod4_lower`, `thm_k3mod4_lower_secureDominationNumber`).
- [`OddKMod4Eq3.lean`](Papers/arxiv_2610_28222/OddKMod4Eq3.lean): Recursive block decomposition (`lem_blocks`), upper bound
  (`thm_k3mod4_upper`), exact formula for $k \equiv 3 \pmod 4$ (`thm_k3mod4`), main theorem
  (`thm_main`), complete odd-order classification (`cor_complete`), strict-gap remark
  (`remark_k3mod4_strict_gap`), and concrete witnesses.

## Source-to-Lean Correspondence

| Paper statement (`Sierpinski_graph_odd_k.tex`) | Lean declaration(s) (`Papers.arxiv_2610_28222.*`) |
| :--- | :--- |
| Theorem 1 | `thm_known_menon_securityNumber`, `thm_known_menon_even`, `thm_known_menon_two_odd`, `thm_known_menon_one`, `thm_known_menon` |
| Theorem 2 | `thm_main`, `thm_main_eq_three`, `thm_main_mod_four_eq_one`, `thm_main_mod_four_eq_three` |
| Lemma 1 | `lem_empty` |
| Lemma 2 | `lem_minocc` |
| Lemma 3 | `lem_minmin` |
| Lemma 4 | `lem_capacity` |
| Lemma 5 | `lem_excess` |
| Proposition 1 | `prop_suff_high` |
| Proposition 2 | `prop_suff_low` |
| Lemma 6 | `lem_half` (from `SimpleGraph.ceil_half_card_le_secureDominationNumber`) |
| Lemma 7 | `lem_regular_even`, `lem_regular_odd`, `lem_regular` |
| Theorem 3 | `thm_n3` |
| Corollary 1 | `cor_n3_noextreme` |
| Lemma 8 | `lem_ham` |
| Theorem 4 | `thm_k3` |
| Lemma 9 | `lem_codes_odd`, `lem_codes_even`, `lem_codes` |
| Corollary 2 | `cor_code_size_even`, `cor_code_size_odd`, `cor_code_size` |
| Lemma 10 | `lem_petersen` (from `Graph.exists_isTwoFactorization_of_isRegularOfDegree_two_mul`) |
| Theorem 5 | `thm_k1` |
| Lemma 11 | `lem_direction_count` |
| Lemma 12 | `lem_U_excess` |
| Lemma 13 | `lem_Z_excess` |
| Theorem 6 | `thm_k3mod4_lower`, `thm_k3mod4_lower_secureDominationNumber` |
| Lemma 14 | `lem_blocks_iso`, `lem_blocks_bridge_extreme`, `lem_blocks` |
| Theorem 7 | `thm_k3mod4_upper` |
| Theorem 8 | `thm_k3mod4` |
| Corollary 3 | `cor_complete` |
| Remark 1 | `remark_k3mod4_strict_gap`, `witness_k7_n4_remark` |

## Verification

```bash
lake build \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.TerminalClique \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.PerfectCode
lake exe runLinter --no-build \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.TerminalClique \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.PerfectCode
lake exe module-system Papers.arxiv_2610_28222 \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.TerminalClique \
  PaperLib.Combinatorics.SimpleGraph.SierpinskiGraph.PerfectCode
```
