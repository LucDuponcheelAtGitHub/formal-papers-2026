# Generating Dicke State Graphs (`arXiv:2609.22564v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source examined: `main.tex` (`arXiv:2609.22564v1`,
Rebekah Herrman, *Generating Dicke State Graphs*).

No mathematical discrepancies were found across the compiled definitions, lemmas, propositions,
theorems, corollaries, and diagrammatic examples in `arXiv:2609.22564v1`.

### Precision & Domain Notes

1. **Zero-spectator mode identification**:
   When $b = 0$ (equivalently $2k = a$), Definition `def:gadget` specifies $\sigma = \text{sink}$
   and Corollary `cor:design` notes that no spectator modes are needed. In the formalization,
   `dickeGadgetGraph A B σ` is defined for arbitrary $B$ and $\sigma$,
   `dickeGadgetGraph_sink_eq_source_of_isEmpty` proves that the `sink` and `source` experiment
   graphs coincide identically when $B$ is empty, and `designMode a k` selects `.sink` when
   $2k = a$.

2. **Half-filling inequality**:
   Corollary `cor:opt` states $k \ge a / 2$ over the real rationals. To avoid natural-number
   integer division truncation ($5 / 2 = 2$ in $\mathbb{N}$), `designRule_modeCount_ge_half` and
   `designRule_modeOptimal_ge_half` state the exact equivalent inequality `a ≤ 2 * k`.

3. **Natural-number boundary at $a = 0$**:
   Corollary `cor:design` states $a \ge 1$. Because the trivial zero-qubit case $a = 0, k = 0$
   also satisfies `designRule` (`b = 0`, `n = 0`, single empty matching, weight-$0$ state
   $|D_0^0\rangle \otimes |0^0\rangle$), `designRule` omits the superfluous `1 ≤ a` guard.

## Source & Attribution

- **Title**: *Generating Dicke State Graphs*
- **Author(s)**: Rebekah Herrman
- **Copyright**: Copyright © 2026 Rebekah Herrman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.22564 (`arXiv:2609.22564v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and
diagrammatic examples in `main.tex` (`arXiv:2609.22564v1`)
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms.

A few minor boundary generalizations are noted explicitly:
- `doubledCoreGraph` and `dickeGadgetGraph` are defined for arbitrary finite (or infinite, for
  the graph structure itself) signal and spectator types without baking `1 ≤ a`, `b ≤ a`, or
  `b = 0 → σ = .sink` into the graph carrier; when `B` is empty (`b = 0`),
  `dickeGadgetGraph_sink_eq_source_of_isEmpty` proves the two modes yield identical experiment
  graphs, and `designMode` chooses `.sink` whenever `b = 0` (`2 * k = a`).
- `designSpectators`, `designMode`, `targetWeight_design`, and `designRule` handle `a = 0, k = 0`
  (`|D_0^0⟩ ⊗ |0^0⟩`) cleanly without restricting to `1 ≤ a`.
- The half-filling lower bound `k ≥ a / 2` of Corollary `cor:opt` is stated using `a ≤ 2 * k` to
  avoid natural-number integer division truncation when `a` is odd.

See `## Formalization Notes` for details.

## Module Inventory

- `PaperLib/LinearAlgebra/QuantumInformation/DickeState.lean`: Hamming weight `bitWeight` of
  Boolean bitstrings, weight-subset bijection, binomial weight count, unnormalized and normalized
  Dicke states $|D_k^n\rangle$, $\ell^2$ norm and normalization verification, multi-qubit tensor
  product `qubitTensor`, projective proportionality `AreProportional`, and entanglement separation
  $|D_k^a\rangle \otimes |0^b\rangle \not\propto |D_k^{a+b}\rangle$ for $0 < k \le a$ and $b > 0$.
- `Papers/arxiv_2609_22564/ExperimentGraph.lean`: loopless multigraph model of photonic quantum
  experiments (`ExperimentGraph`), half-edge mode colorings (`PhotonMode`), excitation yields,
  single-excitation and excitation-balanced predicates (`def:eg`), coincidences (perfect matchings),
  registered excitation sets and computational-basis states, multiplicity, post-selected quantum
  state (`def:sig`), excitation additivity (`lem:additive`), and mode-number parity /
  single-excitation ceiling (`prop:ceiling`).
- `Papers/arxiv_2609_22564/DoubledCore.lean`: doubled complete core gadget (`def:doubled`),
  canonical pairing bijection `coreCoincidenceEquiv`, coincidence count
  $2^m (2m - 1)!! = (2m)! / m!$, and emptiness for odd mode counts via
  `TauCeti.PerfectMatching`.
- `Papers/arxiv_2609_22564/CoreGadget.lean`: $\texttt{G}(a, b, \sigma)$ gadget family
  (`def:gadget`), mode-invariance equivalence `gadgetCoincidenceModeEquiv`, canonical decomposition
  `gadgetCoincidenceEquiv` and `gadgetCanonicalEquiv` (`lem:canon`), and signal-subset predicate
  `RegistersSignalSubset`.
- `Papers/arxiv_2609_22564/GadgetFibers.lean`: sink and source fiber equivalences
  `gadgetSinkFiberEquiv` and `gadgetSourceFiberEquiv`, excitation weight conservation and spectator
  vacuum support characterization (`thm:weight`), and coincidence count `a! / ((a - b) / 2)!`.
- `Papers/arxiv_2609_22564/DickeGeneration.lean`: exact uniform fiber multiplicity
  $\mu(S) = (n / 2)!$, full weight-$k$ support, projective proportionality
  `dickeGadgetGraph_postSelectedState_areProportional` (`thm:main`), dual coincidence count
  identities and mode independence (`thm:count`), constructive spectator design rule (`cor:design`),
  and half-filling mode optimality (`cor:opt`).
- `Papers/arxiv_2609_22564/BipartiteCounterexample.lean`: experiment graph automorphisms
  (`ExperimentGraph.Aut`), vertex- and edge-transitivity, doubled complete bipartite graph
  $K_{3,3}$ (`doubleK33Graph`, `fig:k33-full`), full classification of its $48$ coincidences and
  exact pattern multiplicities $r!(3 - r)!$, and proof that its post-selected state is not
  projectively proportional to $|D_3^6\rangle$.
- `Papers/arxiv_2609_22564/Examples.lean`: even-size doubled complete core generation for
  $a = 2d$, concrete verifications of Figures `fig:k6-full`, `fig:n6-full`, and `fig:n6-matching`,
  and explicit design-rule parameter witnesses.
- `Papers/arxiv_2609_22564.lean`: root barrel module re-exporting all submodules.

## Source Correspondence

| Source label | Primary Lean declaration(s) |
|:--- |:--- |
|  | `ExperimentGraph`, `excitedArms`, `excitationYield`, `IsSingleExcitation`, `IsExcitationBalanced` |
|  | `ExperimentGraph.Coincidence`, `registeredSet`, `registeredWord`, `multiplicity`, `postSelectedState` |
|  | `ncard_registeredSet_eq_sum_excitationYield`, `wordWeight_registeredWord_eq_sum_excitationYield` |
|  | `even_ncard_vertexSet_of_nonempty_coincidence`, `IsSingleExcitation.ncard_registeredSet_le`, `IsSingleExcitation.forall_ncard_registeredSet_eq_iff`, `IsSingleExcitation.two_mul_le_of_wordWeight_eq` |
|  | `CoreEdge`, `doubledCoreGraph`, `card_coreEdge`, `coreCoincidenceEquiv`, `card_coreCoincidence` |
|  | `figK6_card_crystals`, `figK6_card_coincidence`, `figK6_bitWeight`, `figK6_multiplicity`, `figK6_areProportional` |
|  | `figN6Sink_card_paths`, `figN6Sink_card_crystals`, `figN6Sink_card_coincidence`, `figN6Sink_multiplicity`, `figN6Sink_card_support`, `figN6Sink_areProportional`, `figN6Source_card_coincidence`, `figN6Source_areProportional` |
|  | `figN6Edge13`, `figN6Edge24`, `figN6Edge56`, `figN6Matching`, `figN6Matching_registeredWord`, `figN6Matching_bitWeight` |
|  | `GadgetMode`, `targetWeight`, `GadgetEdge`, `dickeGadgetGraph`, `dickeGadgetGraph_isSingleExcitation`, `dickeGadgetGraph_isExcitationBalanced_source`, `dickeGadgetGraph_sink_eq_source_of_isEmpty` |
|  | `gadgetCoincidenceEquiv`, `gadgetCanonicalEquiv`, `RegistersSignalSubset` |
|  | `dickeGadgetGraph_ncard_registeredSet_eq`, `dickeGadgetGraph_bitWeight_registeredWord_eq`, `dickeGadgetGraph_postSelectedState_support`, `dickeGadgetGraph_postSelectedState_eq_sum_weight` |
|  | `card_gadget_fiber_eq`, `dickeGadgetGraph_multiplicity_append_false`, `dickeGadgetGraph_multiplicity_eq_ite`, `dickeGadgetGraph_forall_weight_pos`, `dickeGadgetGraph_card_support_eq_choose`, `dickeGadgetGraph_postSelectedState_eq_smul_qubitTensor_dickeState`, `dickeGadgetGraph_postSelectedState_areProportional` |
|  | `card_gadgetCoincidence`, `card_gadgetCoincidence_eq_div`, `card_gadgetCoincidence_eq_choose_mul_factorial`, `card_gadgetCoincidence_sink_eq_source`, `card_gadgetCoincidence_eq_div_and_choose` |
|  | `designSpectators`, `designMode`, `targetWeight_design`, `designRule` |
|  | `designRule_modeCount_ge_half`, `designRule_modeOptimal_ge_half`, `designRule_modeCount_lt_half` |
|  | `ExperimentGraph.Aut`, `doubleBipartiteGraph`, `doubleK33Graph`, `doubleK33Graph_isVertexTransitive`, `doubleK33Graph_isEdgeTransitive`, `doubleK33Graph_multiplicity_eq`, `doubleK33Graph_not_areProportional_dickeState` |
