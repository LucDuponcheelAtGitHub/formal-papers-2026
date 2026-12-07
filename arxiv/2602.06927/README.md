# Formalization of *Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Siddharth Namachivayam, *Topological Semantics for Common Inductive Knowledge* (`arXiv:2602.06927v3`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axiomatized pillars (`megatheorem`s) or conjectures.

## Source & Attribution

- **Title**: *Topological Semantics for Common Inductive Knowledge*
- **Author(s)**: Siddharth Namachivayam
- **Copyright**: Copyright © 2026 Siddharth Namachivayam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06927 (`arXiv:2602.06927v3`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All formalizable mathematical definitions, lemmas, propositions, theorems, corollaries, and figures (`diffh.png`, `Diagram.png`) from Sections 2–7 of `example.tex` (`arXiv:2602.06927v3`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one source adjustment verified alongside finite counterexamples:

1. **Backward direction of $\mathbf{Ax}_{\mathsf{R}}$ (`example.tex:632, 693–697`, `arXiv:2602.06927v3`)**: Section 5 (`example.tex:632`) and Section 6 (`example.tex:693–697`) state the axiom schema $\mathbf{Ax}_{\mathsf{R}}$ as a biconditional $\mathbb{R}_i \varphi \leftrightarrow \mathbb{R}_i \mathbb{R}_i \varphi$, and the Section 6 proof (`example.tex:697`) infers $\mathbf{R}_i(\mathbf{R}_i(W)) \subseteq \mathbf{R}_i(W)$ from $\mathbf{R}_i(W) \cap E^*$ being $1$-open in $\mathcal{T}_i \mid E^*$. While the forward implication $\mathbb{R}_i \varphi \to \mathbb{R}_i \mathbb{R}_i \varphi$ holds on all inductive frames (`Papers.arxiv_2602_06927.InductiveFrame.reasonOp_subset_reasonOp_reasonOp`, `Papers.arxiv_2602_06927.valid_axRImp`) and the biconditional holds on all deductive frames ($n_i = 0$, `Papers.arxiv_2602_06927.InductiveFrame.reasonOp_reasonOp_subset_of_tolerance_zero`, `Papers.arxiv_2602_06927.originalDerives_sound_of_deductive`), whenever agent $i$ has switching tolerance $n_i \ge 1$ a proper non-empty clopen subset of $E^*$ is both $1$-open and $1$-closed in $\mathcal{T}_i \mid E^*$ without being $0$-closed. Over `Fin 3`, `Papers.arxiv_2602_06927.axRCounterBasis` (with evidence sets $\{\{0\}, \{1, 2\}, \Omega\}$) yields $\mathbf{R}_i(\{0, 1\}) = \{0\}$ and $\mathbf{R}_i(\mathbf{R}_i(\{0, 1\})) = \Omega$ for every $n \ge 1$, refuting both the backward implication and the biconditional (`Papers.arxiv_2602_06927.axR_backward_counterexample`, `Papers.arxiv_2602_06927.originalAxiom_axR_not_valid`, `Papers.arxiv_2602_06927.originalDerives_not_sound`, `Papers.arxiv_2602_06927.originalAxiom_axR_not_valid_univ`, `Papers.arxiv_2602_06927.originalDerives_not_sound_univ`). Restricting $\mathbf{Ax}_{\mathsf{R}}$ to the forward implication `Papers.arxiv_2602_06927.RepairedAxiom.axRImp` preserves every derived rule of Section 2 (`Papers/arxiv_2602_06927/Syntax.lean`) and establishes full soundness over all inductive frames (`Papers.arxiv_2602_06927.repairedDerives_sound`).

## Module Map

### Shared Topological Foundations (`PaperLib`)

- `PaperLib.Topology.Sets.KuratowskiInterior`: Kuratowski interior operators (`TopologicalSpace.IsKuratowskiInteriorOp`), complement duality (`TopologicalSpace.dualSetOp`), induced topology `TopologicalSpace.kuratowskiInteriorTopology`, interior recovery, and order isomorphisms with `(TopologicalSpace X)ᵒᵈ`.
- `PaperLib.Topology.Sets.DifferenceHierarchy`: Finite topological difference hierarchy (`Topology.nestedDiff`, `Topology.IsDiffOpen`, `Topology.IsDiffClosed`, `Topology.IsDiffClopen`), monotonicity and strict interleaving (`diffh.png`), locally closed characterization at level $2$, intersection stability, union gluing, finite $2$-open union decomposition, and Euclidean separation witnesses.

### Paper Formalization (`Papers/arxiv_2602_06927/`)

- `Papers/arxiv_2602_06927.lean`: Root export module re-exporting all submodules below.
- `Papers/arxiv_2602_06927/Syntax.lean`: Epistemic language `Formula`, literal (`OriginalAxiom`/`OriginalDerives`) and restricted (`RepairedAxiom`/`RepairedDerives`) deductive systems (Section 5), and all derived syntactic rules from Section 2.
- `Papers/arxiv_2602_06927/InfoBasis.lean`: Information bases `InfoBasis`, decision methods, switching sequences, Lemma 3.0 (stabilization), Theorem 3.0, Lemma 3.1, and Corollary 3.0.
- `Papers/arxiv_2602_06927/Learning.lean`: Starting points (`HasStartingPoint`), switch complexity `minSwitches`, Theorem 3.1, Lemma 3.2, Corollary 3.1, relativized reason predicates `GivesReasonYes` and `GivesReasonNo`, Lemma 3.3, Lemma 3.4, Theorem 3.2, Corollary 3.2, and Sierpinski-space witnesses.
- `Papers/arxiv_2602_06927/Semantics.lean`: Inductive frames `InductiveFrame`, operators $\mathbf{R}_i$, $\mathbf{I}_{i@W}$, $\mathbf{B}_{i@W}$, $\mathbf{S}_i$, $\mathbf{G}_W$, and $\mathbf{C}$, Lewis **L1**/**L2** equivalence (`InductiveFrame.lewisL1Step`, `InductiveFrame.iInter_lewisL1Step_eq_generatesCIKOp`), Lemma 4.0–4.5, Theorem 4.0–4.5, Kuratowski topologies `agentTopology` and `cikTopology`, positive-tolerance invariance, and Section 5 model validity (`InductiveModel`, `Valid`, `ValidInDeductiveFrames`).
- `Papers/arxiv_2602_06927/DiagramExample.lean`: Explicit verification of the Alice and Bob three-world example from `Diagram.png` (`aliceBob_diagram_example`, `aliceBob_diagram_example_lewisCIKOp`) and its arbitrary-switching-tolerance generalization (`aliceBob_arbitrary_tolerance_shift`).
- `Papers/arxiv_2602_06927/Soundness.lean`: Axiom and rule validity, Lemma 6.0, Lemma 6.1, Kleene/Tarski greatest-fixed-point proof of $\mathbf{R}_{\mathsf{G}}$, soundness of `RepairedDerives` (`repairedDerives_sound`), deductive-frame soundness of `OriginalDerives` (`originalDerives_sound_of_deductive`), and the `Fin 3` counterexamples (`axR_backward_counterexample`, `originalAxiom_axR_not_valid`, `originalDerives_not_sound`, `originalAxiom_axR_not_valid_univ`, `originalDerives_not_sound_univ`) refuting backward $\mathbf{Ax}_{\mathsf{R}}$ when $n_i \ge 1$.
- `Papers/arxiv_2602_06927/CoordinatedAttack.lean`: Attestation answers, strategies, protocols, `SolvesCoordinatedAttack` (Validity, Agreement, Nontriviality), Theorem 7.0, Theorem 7.1, Lewisian `lewisCIKOp`, Lemma 7.0 (`lewisCIKOp_subset_cikOp`, `successSet_subset_cikOp`), Lemma 7.1 and `minDiffOpenIndex`, Theorem 7.2 (single-frame, empty-core equality `lewisCIKOp_eq_cikOp_of_minDiffOpenIndex_le`, and positive-tolerance threshold form for Footnote 12), and finite non-vacuity/sharpness witnesses (`coordinatedAttack_witness`, `coordinatedAttack_impossibility_witness`, `aliceBob_arbitrary_tolerance_shift_lewisCIKOp`, `infinite_frames_lewisCIKOp_ne_cikOp`).
