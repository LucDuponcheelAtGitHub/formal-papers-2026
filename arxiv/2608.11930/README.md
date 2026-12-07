# Exact Common-Card Overlap for Nonisomorphic Graphs (`arXiv:2608.11930`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nonisomorphic Graphs Can Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards*
- **Author(s)**: Sergey Ivanov
- **Copyright**: Copyright © 2026 Sergey Ivanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.11930 (`arXiv:2608.11930v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Machine-checked Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Sergey Ivanov, *Nonisomorphic Graphs Can Share an Arbitrarily Large Fraction of Their Vertex-Deleted Cards* (`arXiv:2608.11930`, source file `Common_Card_Overlap_Fixed_r_v4.tex`).

Every theorem, lemma, and corollary from Sections 1–5 (as well as the explicit `n = 78` and `C_5 ⊔ K_1` `n = 234` verification rows in Section 4) is proved directly in Lean without external tools:

- **Section 2 (78-vertex counterexample to the Strong Reconstruction Conjecture)**:
  Explicit construction of the 4-port 12-vertex selector (`fig:gadget`), bijection between its six green neighborhoods and the $\mathrm{Even}(4)$-orbit of $P_4$, proof of Lemma `lem:A4` (induced port permutations are precisely $\mathrm{Even}(4)$), proof of Theorem `thm:78` (connected, nonisomorphic 78-vertex graphs with identical degree sequences and $b(G,H) \ge 51 > 50 = Q(78)$), and a complete mathematical proof of the exact overlap $b(G,H) = 51$ (Row 1 of Table `tab:checks`).
- **Section 3 (General fixed-$r$ construction and asymptotic full-deck overlap)**:
  Construction of the seed graph $X_r$ ($r = 2k \ge 4$) with $|\mathrm{Aut}(X_r)| = k!$ all lying in $\mathrm{Even}(r)$, its orbit $\mathcal{F}_r$ of size $r!/(2k!)$, pair-incidence multiplicity $\lambda = |\mathcal{F}_r|(k+1)/(2(2k-1))$, strict layer-degree separation, Lemma `lem:selector` (`S_r` port-automorphism parity), Lemma `lem:blowup` (`S_r(\mathbf a) \cong S_r(\mathbf b)` via false-twin recognition), Theorem `thm:main` (connected, nonisomorphic, same degree sequence, order $n_{r,t}$, overlap $b(G_{r,t},H_{r,t}) \ge L_{r,t}$, and $\liminf_{t\to\infty} b/n \ge 1 - 1/r$), and Corollary `cor:limsup` ($\limsup_{n\to\infty} B(n)/n = 1$).
- **Section 4 (Compact variants) & Section 5 (Rational comparison curves)**:
  Proof of the exact rational formulas for $r = 4, 6, 10$ ($3/4 - 7.5/n$, $5/6 - 60/n$, $9/10 - 13644/n$), together with the full construction for Row 4 of Table `tab:checks` using the alternative 6-port seed $C_5 \sqcup K_1$: automorphism group $D_5 \subset \mathrm{Even}(6)$ of order $10$, orbit size $36$, 57-vertex selector ($5 < 14 < 40$ layer degrees), 234-vertex connected nonisomorphic blowup pair at $t = 27$ with identical degree sequences, and direct proof of exact overlap $b(G,H) = 155 > 154 = Q(234)$.

## Formalization Scope & Boundaries

- Rows 2–3 of Table `tab:checks` report numerical experiments run with an unspecified compact 5-port selector (not defined in the preprint) and Brendan McKay's external `nauty labelg -S` canonical labeler; those two unspecified 5-port instances and the external `nauty` runs are omitted. Row 1 ($b(G,H) = 51$ at $n = 78$, `graph78_deckOverlap_eq`) and Row 4 ($b(G,H) = 155$ at $n = 234$ from $C_5 \sqcup K_1$, `altSixGraph_deckOverlap_eq`, `altSix_234`) are proved directly under standard Lean axioms.

## Section-to-Module Mapping

| Preprint section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Sec. 1–2 (`sec:78`, `fig:gadget`, `lem:A4`) | `Papers/arxiv_2608_11930/SeventyEightGadget.lean` | `bbfQ`, `bbfQ_78`, `selEdges`, `sel4Graph`, `sel4_portPerm_iff`, `blowup4Graph`, `blowup4_iso_iff` |
| Sec. 2 & Table `tab:checks` row 1 (`thm:78`) | `Papers/arxiv_2608_11930/SeventyEight.lean` | `graph78G`, `graph78H`, `graph78G_connected`, `graph78H_connected`, `graph78_not_iso`, `graph78_sameDegreeSequence`, `graph78_deckOverlap_ge`, `graph78_deckOverlap_gt_bbfQ`, `thm_78`, `graph78_deckOverlap_eq` |
| Sec. 3 (`sec:general`, `lem:selector`) | `Papers/arxiv_2608_11930/Selector.lean` | `seedGraph`, `seedAut_even`, `seedAut_card`, `orbitFamily`, `card_orbitFamily`, `pairMultiplicity`, `selectorGraph`, `selector_portPerm_iff` |
| Sec. 3 (`lem:blowup`) | `Papers/arxiv_2608_11930/Blowup.lean` | `BlowupVertex`, `blowupGraph`, `blowupGraph_connected`, `blowupGraph_sameDegreeSequence_of_perm`, `hasNontrivialFalseTwin_blowupGraph_iff`, `blowupGraph_iso_iff` |
| Sec. 3, 5 (`thm:main`, `cor:limsup`, `sec:plot`) | `Papers/arxiv_2608_11930/Main.lean` | `mainGraphG`, `mainGraphH`, `thm_main`, `exists_ge_connected_not_iso_sameDegreeSequence_overlap_gt`, `infinite_connected_not_iso_sameDegreeSequence_overlap_gt`, `limsup_maxDeckOverlap_div_eq_one`, `overlapFraction_eq_two`, `overlapFraction_eq_three`, `overlapFraction_eq_five` |
| Sec. 4 (`sec:experiment`, `tab:checks` row 4) | `Papers/arxiv_2608_11930/AltSixGadget.lean` | `altSixSeed`, `altSixSeedAut_card`, `altSixOrbit_card`, `altSixPairFreq_val`, `altSixSelGraph`, `altSixSel_portPerm_iff`, `altSixBlowupGraph`, `altSixBlowup_iso_iff` |
| Sec. 4 (`tab:checks` row 4, `n = 234`) | `Papers/arxiv_2608_11930/AltSix.lean` | `altSixOrder_val`, `altSixGraphG`, `altSixGraphH`, `altSixGraph_deckOverlap_ge`, `altSixGraph_deckOverlap_eq`, `altSix_234` |
| Reusable graph reconstruction API | `PaperLib/Combinatorics/SimpleGraph/VertexDeck.lean` | `SimpleGraph.vertexCard`, `SimpleGraph.vertexDeck`, `SimpleGraph.deckOverlap`, `SimpleGraph.maxDeckOverlap`, `SimpleGraph.ReconstructionConjecture`, `SimpleGraph.SameDegreeSequence` |
| Umbrella export | `Papers/arxiv_2608_11930.lean` | Re-exports all paper modules |
