# Formalization of `arXiv:2606.06905`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Peng Li and Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters* (`arXiv:2606.06905`, compiled source `2026-06-05_v39_SIAMDM_orlogr_article.tex`).

All modules compile with zero `sorry`s purely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external literature axioms. Every compiled mathematical definition, lemma, proposition, theorem, corollary, and open-problem implication of `arXiv:2606.06905` is proved from first principles, including both the conflict-packing upper bound (`thm_upper`) and the snowflake-obstruction lower bound (`prop_lower`), modulo the standard exclusivity repair to `def:linked-certificate` documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

### Statement Notes & Errata for `arXiv:2606.06905`

Notes on source discrepancies observed while formalizing `arXiv:2606.06905` (`2026-06-05_v39_SIAMDM_orlogr_article.tex`).

### 1. Exclusivity Hypothesis Omitted in Linked Edge-Quartet Certificates (Case 1 — Repaired)

- **Source location**: Section 2, Definition (`\label{def:linked-certificate}`, lines 125–131) and Theorem (`\label{thm:linked-definitive}`, lines 133–135) of `2026-06-05_v39_SIAMDM_orlogr_article.tex` (`arXiv:2606.06905`).
- **Note**: The paper's definition of a linked edge-quartet certificate requires each `q_e` to distinguish `e` and requires adjacent internal edges `e, f` in `H(T)` to satisfy `|labels(q_e) ∩ labels(q_f)| = 3` and distinguish `e` and `f` in the induced 5-leaf subtree, but omits the explicit exclusivity condition from Huber, Moulton, and Steel (2005) that `q_e` must not also distinguish the adjacent edge `f`. Without exclusivity, `thm:linked-definitive` does not hold literally.
- **Counterexample witness (`Papers.arxiv_2606_06905.fiveLeaf_literal_linked_counterexample`)**: On the 5-leaf binary caterpillar `SimpleGraph.fiveLeafTree` (with internal chain `0 -- 1 -- 2` and internal edges `e₀ = s(0, 1)` and `e₁ = s(1, 2)`), the assignment `fiveLeafLiteralCert` (`q_{e₀} = 01 | 23`, `q_{e₁} = 01 | 34`) distinguishes each assigned edge and shares three labels `{0, 1, 3}` across adjacent internal edges, yet fails exclusivity (`01 | 34` also distinguishes `s(0, 1)`) and fails to define `fiveLeafTree` (swapping leaves `2` and `4` gives a non-isomorphic binary 5-leaf tree displaying both `01 | 23` and `01 | 34`). Paired with positive non-vacuity witness `Papers.arxiv_2606_06905.fiveLeaf_non_vacuity` (`fiveLeafGoodCert`).
- **Repair & downstream impact**: `SimpleGraph.IsLinkedQuartetCertificate` includes the exclusivity field `not_distinguishes_adj`, under which `Papers.arxiv_2606_06905.linkedCertificate_definesByQuartets` and `Papers.arxiv_2606_06905.thm_linked_definitive_binary` hold without exception. Moreover, the paper's transition certificate `Papers.arxiv_2606_06905.transitionCertificate` satisfies exclusivity (`Papers.arxiv_2606_06905.transitionCertificate_isLinked`), so all downstream sections (`sec:packing`, `sec:certificate`, `sec:upper`, `thm:main`) go through verbatim.

### 2. Sharper Load Bound in Lemma `\label{lem:transition-width}` (Explanatory Note)

- **Source location**: Section 4, Lemma (`\label{lem:transition-width}`, lines 237–263) of `2026-06-05_v39_SIAMDM_orlogr_article.tex` (`arXiv:2606.06905`).
- **Observation**: The paper states `λ(Q_tr) ≤ 4L + 4`, adding `+4` for endpoint/pendant cases. Because every directed internal branch `b = (u, v)` serves as a side branch for at most `2` internal edges (those incident to `u` other than `{u, v}`) and every internal edge `f ∈ S(e)` already appears along the transition walk of one of `e`'s side branches (of total count `≤ 2L` per orientation of `f`), the formalization establishes the slightly tighter bound `λ(Q_tr) ≤ 4L` (`Papers.arxiv_2606_06905.transitionCertificate_maxLoadCard_le`) and `ρ(Q_tr) ≤ 8L` (`Papers.arxiv_2606_06905.transitionCertificate_routingWidth_le`), which trivially implies `≤ 8L + 4 = 16⌈log₂(m + 2)⌉ + 4` (`Papers.arxiv_2606_06905.exists_linkedCertificate_routingWidth_le`).

## Source & Attribution

- **Title**: *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel Bound with $r$-State Characters*
- **Author(s)**: Peng Li, Yangjing Long
- **Copyright**: Copyright © 2026 Peng Li, Yangjing Long (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06905 (`arXiv:2606.06905v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Unconditional lower bound without external axioms**: Rather than axiomatizing the three-character snowflake characterization of Huber, Linz, Moulton, and Semple (2024), `SnowflakeLowerBound.lean` proves directly via edge-separation matching and cyclic subtree rewiring that any binary phylogenetic tree containing an internal snowflake cannot be defined by at most 3 characters, giving `3 * r + 1 ≤ sempleSteelThreshold r` (`prop_lower`) under standard Lean axioms.
- **Statement repair on `def:linked-certificate` (`## Formalization Notes`)**: The literal prose of `def:linked-certificate` omits the exclusivity condition (`not_distinguishes_adj`) from Huber--Moulton--Steel (2005). Adding exclusivity makes `IsLinkedQuartetCertificate` both sound (`thm:linked-definitive`) and satisfied by the paper's transition certificate (`transitionCertificate_isLinked`), while `fiveLeaf_literal_linked_counterexample` refutes the literal non-exclusive version on a 5-leaf binary caterpillar.
- **Section 7 open problems**: The open conjecture (`LinearCharacterThresholdConjecture`) and open questions (`BoundedConflictDegreeQuestion`, `SemidyadicBlockPartitionQuestion`) are defined as canonical `Prop` predicates in `PaperLib.Combinatorics.UnrootedPhylogeny.CharacterThreshold`, and their implications in Section 7 (`three_optimal_in_linearThreshold`, `linearCharacterThresholdConjecture_implies_optimal`, `boundedConflictDegreeQuestion_imp_linear_threshold`, `semidyadicBlockPartitionQuestion_imp_linear_threshold`) are proved conditionally on those `Prop` hypotheses.

## Module Architecture

### Paper Modules (`Papers.arxiv_2606_06905`)

- `Papers/arxiv_2606_06905.lean`: Top-level umbrella module exporting the formalization.
- [`ConflictPacking.lean`](Papers/arxiv_2606_06905/ConflictPacking.lean): Sections 2–3 (`def:linked-certificate`, `thm:linked-definitive`, `def:conflict`, `thm:routing-packing`), same-side support `S(e)`, conflict graph `Γ(Q)`, routing width `ρ(Q) = σ(Q) + λ(Q)`, Hajnal--Szemerédi equitable packing (`definesByRStateCharacters_of_routingWidth_le`), 5-leaf positive and non-exclusive counterexample witnesses, and `m = 0, 1` witnesses (`clawGraph 3`, `quartetTree`).
- [`ShortTransition.lean`](Papers/arxiv_2606_06905/ShortTransition.lean): Section 4 (`lem:short-transition`) — rotational cyclic-order frames `neighborFrame`, deterministic transition walks `transitionNext` / `transitionWalk`, unique-predecessor injectivity, and the probabilistic union-bound proof of `exists_short_transition` (`≤ 2 * Nat.clog 2 (Nat.card V + 1)`).
- [`TransitionCertificate.lean`](Papers/arxiv_2606_06905/TransitionCertificate.lean): Section 4 (`lem:transition-linked`, `lem:transition-width`) — pendant and guide leaves (`primaryPendantLeaf`, `guideLeaf`), the transition quartet certificate `transitionCertificate`, linkedness (`transitionCertificate_isLinked`), support bound `σ ≤ 4L`, sharpened load bound `λ ≤ 4L` (`≤ 4L + 4`), and logarithmic routing-width bound `exists_linkedCertificate_routingWidth_le`.
- [`Domination.lean`](Papers/arxiv_2606_06905/Domination.lean): Section 5 (`lem:domination`) — natural-ceiling bridges (`natCeil_logb_two_eq_clog`, `natCeil_div_eq`), exact evaluations `M_3 = 446` and `M_4 = 662`, dyadic interval proofs for `q = 3, 4`, calculus monotonicity proof for `q ≥ 5` (`domination_ceil_div_ge`), and `isBigO_threshold_bound`.
- [`UpperBound.lean`](Papers/arxiv_2606_06905/UpperBound.lean): Section 5 (`thm:upper`) — explicit upper threshold `upperThreshold r`, nonemptiness of the threshold defining set (`sempleSteelThreshold_set_nonempty`), `thm_upper`, and exact evaluations `upperThreshold 4 = 449` and `upperThreshold 5 = 665`.
- [`SnowflakeLowerBound.lean`](Papers/arxiv_2606_06905/SnowflakeLowerBound.lean): Section 6 (`prop:lower`) — `IsInternalSnowflake`, cyclic subtree rewiring `snowflakeRewire`, 3-character snowflake obstruction `not_definesByBinaryCharacters_of_snowflake`, explicit 12-leaf witness `snowflake12` and glued extensions to `n ≥ 12`, and `prop_lower_conditional`.
- [`MainTheorems.lean`](Papers/arxiv_2606_06905/MainTheorems.lean): Sections 1, 6, and 7 — `prop_lower`, `thm_main`, `sempleSteelThreshold_isBigO`, `sempleSteelThreshold_four_bounds`, `sempleSteelThreshold_five_bounds`, `thm_linked_definitive_binary`, real-ceiling variants, `three_optimal_in_linearThreshold`, `linearCharacterThresholdConjecture_implies_optimal`, `boundedConflictDegreeQuestion_imp_linear_threshold`, and `semidyadicBlockPartitionQuestion_imp_linear_threshold`.

### Reusable Shared Phylogeny & Graph Modules (`PaperLib`)

- `PaperLib.Combinatorics.UnrootedPhylogeny.Defs`: Unrooted phylogenetic and binary phylogenetic `X`-trees, `XTreeIso`, internal tree/edge counting, convex characters, and edge-cut characters.
- `PaperLib.Combinatorics.UnrootedPhylogeny.Quartet`: Unrooted quartets `ab | cd`, quartet display, and distinguished internal edges.
- `PaperLib.Combinatorics.UnrootedPhylogeny.SempleSteel`: Nearest-neighbor interchange swaps, separated internal edges, character quotient acyclicity, and the Semple--Steel lower bound.
- `PaperLib.Combinatorics.UnrootedPhylogeny.QuartetSplits`: Universe-polymorphic definability, fixed-anchor quartet transitivity, five-taxon semidyadic inference, and edge split partitions.
- `PaperLib.Combinatorics.UnrootedPhylogeny.QuartetDefinitiveness`: Cherry pruning and quartet definitiveness for binary phylogenetic `X`-trees.
- `PaperLib.Combinatorics.UnrootedPhylogeny.LinkedQuartet`: Exclusivity-repaired linked edge-quartet certificates and the Huber--Moulton--Steel definitiveness theorem.
- `PaperLib.Combinatorics.UnrootedPhylogeny.CharacterThreshold`: Semidyadic closure, convex-edge matching, edge-cut distinctness, `minDefiningCharacters`, `extremalDefiningCharacters`, `sempleSteelThreshold`, and Section 7 open problems.
- `PaperLib.Combinatorics.SimpleGraph.HajnalSzemeredi`, `TreeGluing`, `SubtreeHull`, `RootedTree`, and `PaperLib.NumberTheory.BracketingCover.LogBounds`.
