# Corrigendum for Han's Corrigendum (`arXiv:2601.08949v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Corrigendum for Han's Corrigendum*
- **Author(s)**: Laurence Boxer
- **Copyright**: Copyright © 2026 Laurence Boxer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.08949 (`arXiv:2601.08949v2`); arXiv math.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization covers the mathematical definitions, equivalences, proofs, and counterexamples of Laurence Boxer's *Corrigendum for Han's Corrigendum* (`arXiv:2601.08949v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on the canonical simple-graph digital topology carriers of `PaperLib.Topology.Digital` (`SimpleGraph`, `SimpleGraph.DigitalContinuous`, `SimpleGraph.Digital.IsDigitalIso`, `SimpleGraph.IsLocalDigitalIso`, `SimpleGraph.digitalIntervalGraph`, `SimpleGraph.cycleGraph`, `SimpleGraph.digitalAdjacencyNum`, and `SimpleGraph.IsSimpleClosedCurve`).

> **Formalization note (`arXiv:2601.08949v2`):** Proposition 4.2 (`main.tex:443–464`), which asserts without restriction that Assertion 4.1 is false, fails at the boundary vertex $b = c_{n-1}$ because $0 \in \mathbb{N}^*$ satisfies $p(0) = c_0 \in N(c_{n-1})$ while $0 \notin \bigcup_{e \in p^{-1}(c_{n-1})} N(e)$. Both the sharp boundary characterization and formal disproofs under standard Lean axioms are proved in [`CycleCounterexample.lean`](Papers/arxiv_2601_08949/CycleCounterexample.lean); see [`## Formalization Notes`](#formalization-notes). All other claims in the paper—including Corollary 4.3, which does not depend on Proposition 4.2—are formalized and proved under standard Lean axioms.

- **Sections 2.1–2.2 (Digital images, $c_u$-adjacencies, and digital continuity)**: Low-dimensional $c_u$-adjacency counts in $\mathbb{Z}^1$, $\mathbb{Z}^2$, and $\mathbb{Z}^3$ (`digitalAdjacencyNum_low_dim`) and Rosenfeld's connected-subset and unit-neighborhood characterizations of digital continuity (`digitalContinuous_iff_image_connected`, `digitalContinuous_iff_image_digitalNeighborhood_one`).
- **Sections 2.3 & 3 (Variants of local isomorphisms, pseudo-covering maps, and unique path lifting)**: Formalizations of digital covering maps (`IsDigitalCoveringMap`), pseudo-local (PL) isomorphisms (`IsPLDigitalIso`), weakly local (WL) isomorphisms (`IsWLDigitalIso`), Han pseudo-covering maps (`IsHanPseudoCoveringMap`), Pakdaman pseudocovering maps (`IsPakdamanPseudoCoveringMap`), and digital path lifting (`IsDigitalPathLift`, `HasUniquePathLifting`), together with full proofs of Proposition 2.6 (`isPLDigitalIso_of_isLocalDigitalIso`), Theorem 2.7 (`isDigitalCoveringMap_iff_isLocalDigitalIso`), Theorem 3.2 (`IsHanPseudoCoveringMap.isDigitalCoveringMap`), Theorem 3.4 (`digitalCoveringMap_tfae`, `isDigitalCoveringMap_iff_isWLDigitalIso_and_hasUniquePathLifting`), and the forward implication of Definition 3.5 (`IsDigitalCoveringMap.isPakdamanPseudoCoveringMap`).
- **Section 4 (Circular projection $p : \mathbb{N}^* \to C_n$, Remark 3.10, and Corollary 3.11)**: Formalization of the digital half-line $\mathbb{N}^*$ (`natLineGraph`) and circular projection $p(z) = c_{z \bmod n}$ (`natCycleWrapMap`), the sharp boundary characterization of $p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$ (`preimage_digitalNeighborhood_natCycleWrapMap_iff`, noting the boundary case $b = c_{n-1}$ documented in [`## Formalization Notes`](#formalization-notes)), the full proof of Corollary 4.3 via failure of unique path lifting (`not_hasUniquePathLifting_natCycleWrapMap`, `hanPseudoCovering_implies_wlIso_surjective`, `exists_wlIso_surjective_not_hanPseudoCovering`), and the separation witness for Pakdaman pseudocovering maps (`isPakdamanPseudoCoveringMap_natCycleWrapMap`, `exists_isPakdamanPseudoCoveringMap_not_isDigitalCoveringMap`).
- **Narrative sections**: Section 1 (introductory overview) and Section 5 (historical and bibliographic commentary) consist purely of narrative and bibliographic discussion with no formal mathematical statements.

## Formalization Notes

### Boundary Case in Section 4 (Proposition 4.2 and Assertion 4.1)

- **Source location**: `main.tex:428–464` (`arXiv:2601.08949v2`, Section 4: Assertion 4.1 at `main.tex:435–441` and Proposition 4.2 at `main.tex:443–464`).
- **Discrepancy**: Consider $p : \mathbb{N}^* \to C_n$ ($n \ge 4$, $\mathbb{N}^* = \mathbb{N} \cup \{0\}$) given by $p(z) = c_{z \bmod n}$. Proposition 4.2 states without restriction that Assertion 4.1 is false, i.e., that
  $$p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e)$$
  holds for every $b \in C_n$. While this identity holds for $b = c_0$ and for every $b = c_j$ with $1 \le j \le n - 2$ (as shown in `Papers.arxiv_2601_08949.preimage_digitalNeighborhood_natCycleWrapMap_eq_of_ne_last`), it fails at the final vertex $b = c_{n-1}$:
  1. Since $p(0) = c_0 \in N(c_{n-1})$, we have $0 \in p^{-1}(N(c_{n-1}))$ (`Papers.arxiv_2601_08949.zero_mem_preimage_digitalNeighborhood_last`).
  2. However, $p^{-1}(c_{n-1}) = \{ i \cdot n + (n - 1) \mid i \in \mathbb{N}^* \}$, and for every $e \in p^{-1}(c_{n-1})$ we have $e \ge n - 1 \ge 3$, so $0 \notin \bigcup_{e \in p^{-1}(c_{n-1})} N(e)$ (`Papers.arxiv_2601_08949.zero_notMem_iUnion_preimage_last`). (Note that if the domain were $\mathbb{Z}$ instead of $\mathbb{N}^*$, $-1 \in p^{-1}(c_{n-1})$ would cover $0$; the omission arises from the left boundary $0 \in \mathbb{N}^*$, cf. `Papers.arxiv_2601_08949.intCycleWrapMap_four_witnesses`.)
  3. Minor typographical index slips appear at `main.tex:175` ($n$ for $m$, $x_i$ for $s_i$), `main.tex:324` ($N_\kappa(b, 1)$ for $N_\lambda(b, 1)$), and `main.tex:404` ($N_\kappa(e_i, 1) \cap N_\kappa(e_i, 1)$ for $N_\kappa(e_i, 1) \cap N_\kappa(e_j, 1)$, with `IsPakdamanPseudoCoveringMap` indexing the full fiber `p ⁻¹' {b}` matching Pakdaman's definition so an empty or partial index set cannot satisfy `(1)–(3)` trivially).
- **Impact on Corollary 4.3**: No downstream results depend on Proposition 4.2; Corollary 4.3 remains valid without modification because its proof (`main.tex:478–489`) relies on Theorem 3.4 and the failure of unique path lifting for $\{c_0, c_{n-1}\}$, rather than on Proposition 4.2.
- **Formalization**:
  - Sharp characterization: `Papers.arxiv_2601_08949.preimage_digitalNeighborhood_natCycleWrapMap_iff` (and `Papers.arxiv_2601_08949.preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap_iff` for arbitrary simple closed curves) proves that for every $n \ge 4$ and $b \in \mathrm{Fin}\,n$,
    $$p^{-1}(N(b)) = \bigcup_{e \in p^{-1}(b)} N(e) \iff b \neq c_{n-1}.$$
  - Formal disproofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
    - `Papers.arxiv_2601_08949.not_proposition_4_2` and `Papers.arxiv_2601_08949.not_proposition_4_2_curve` (direct negations of the literal statement of Proposition 4.2 for `cycleGraph n` and arbitrary simple closed curves),
    - `Papers.arxiv_2601_08949.not_forall_preimage_digitalNeighborhood_natCycleWrapMap`, `Papers.arxiv_2601_08949.not_forall_preimage_digitalNeighborhood_natCycleWrapMap_four` (`n = 4`, `b = c_3` witness), and `Papers.arxiv_2601_08949.not_forall_preimage_digitalNeighborhood_natSimpleClosedCurveWrapMap`,
    - `Papers.arxiv_2601_08949.hanAssertion3_10_1_holds` and `Papers.arxiv_2601_08949.hanAssertion3_10_1_curve_holds` (proofs that Assertion 4.1 holds).
  - Standing-hypothesis non-vacuity witness: `Papers.arxiv_2601_08949.section4_standing_hypotheses_nonvacuous`.

## Module Structure

| Source Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Umbrella export | [`Papers/arxiv_2601_08949.lean`](Papers/arxiv_2601_08949/) | Re-exports `CoveringVariants` and `CycleCounterexample` |
| Sections 2.1–2.3, Section 3 | [`Papers/arxiv_2601_08949/CoveringVariants.lean`](Papers/arxiv_2601_08949/CoveringVariants.lean) | `IsDigitalCoveringMap`, `IsPLDigitalIso`, `IsWLDigitalIso`, `IsHanPseudoCoveringMap`, `IsPakdamanPseudoCoveringMap`, `HasUniquePathLifting`, `isPLDigitalIso_of_isLocalDigitalIso`, `isDigitalCoveringMap_iff_isLocalDigitalIso`, `IsHanPseudoCoveringMap.isDigitalCoveringMap`, `digitalCoveringMap_tfae` |
| Section 4, Section 3 separation | [`Papers/arxiv_2601_08949/CycleCounterexample.lean`](Papers/arxiv_2601_08949/CycleCounterexample.lean) | `natLineGraph`, `natCycleWrapMap`, `HanAssertion3_10_1`, `preimage_digitalNeighborhood_natCycleWrapMap_iff`, `hanAssertion3_10_1_holds`, `not_proposition_4_2`, `not_forall_preimage_digitalNeighborhood_natCycleWrapMap`, `not_hasUniquePathLifting_natCycleWrapMap`, `exists_wlIso_surjective_not_hanPseudoCovering`, `exists_isPakdamanPseudoCoveringMap_not_isDigitalCoveringMap`, `section4_standing_hypotheses_nonvacuous` |
