# Formalization of *The 27-qubit Counterexample to the LU-LC Conjecture is Minimal*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Nathan Claudet, *"The 27-qubit Counterexample to the LU-LC Conjecture is Minimal"* (`arXiv:2603.25219`), establishing unconditionally under standard Lean axioms that LU=LC holds for all graph states and pure stabilizer states on at most 26 qubits.

## Source & Attribution

- **Title**: *The 27-qubit Counterexample to the LU-LC Conjecture is Minimal*
- **Author(s)**: Nathan Claudet
- **Copyright**: Copyright © 2026 Nathan Claudet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.25219 (`arXiv:2603.25219v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

The formalization builds directly on canonical carriers from `Mathlib` and `TauCeti`:

- `Mathlib.Combinatorics.SimpleGraph.Basic` (`SimpleGraph`, `SimpleGraph.neighborSet`, `SimpleGraph.IsIndepSet`, `SimpleGraph.induce`)
- `Mathlib.LinearAlgebra.Matrix.UnitaryGroup` (`Matrix.unitaryGroup`, `Matrix.toEuclideanLin`)
- `Mathlib.Analysis.InnerProductSpace.PiL2` (`EuclideanSpace`)
- `Mathlib.Data.ZMod.Basic` (`ZMod 2`)
- `Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic` (`AffineSubspace`)
- `TauCeti.InformationTheory.Coding.Quantum.Stabilizer` (`InformationTheory.Coding.QubitHilbert`, `PauliOp`, `StabilizerCode`, `StabilizerCode.codeSubspace`, `StabilizerCode.numLogicalQubits`)
- `TauCeti.InformationTheory.Coding.Linear.Equivalence` (`TauCeti.LinearCode`, `TauCeti.IsPermutationEquivalent`)

## Module Architecture

Root export module: `Papers/arxiv_2603_25219.lean` (`namespace Papers.arxiv_2603_25219`).

| Module | Role |
| :--- | :--- |
| `Defs.lean` | Single-qubit gates (`hadamard`, `zRot`, `xRot`, `clifford1`), tensor unitaries, `graphState`, `LUEquiv`, `LCEquiv`, `LULCHolds`, `IsStabilizerState`, `LULCHoldsStabilizer`, graph operations (`localComp`, `localCompSet`, `pivot`, `IsTwoIncident`, `twoLocalComp`, `LCRelated`, `LU2LCRelated`), `Props2to4`, `Prop5`, `graphMatrix`, `IsUnitalTriorthogonal`, `BipartiteTriGraph`, `PivotPermRel`, and Figures 1–4 graphs (`ce27Graph`, `ce28Graph`, `candidate16Graph`, `candidate24Graph`). |
| `QuantumOps.lean` | Graph-state phase representation, stabilizer code of a graph state, Appendix Lemma 4 (`angle_is_zero`), and unitary implementation of 1-local complementation (`localCompSet_unitary`, `localComp_unitary`, `lcEquiv_of_lcRelated`). |
| `TwoLCOps.lean` | Proposition 1 (`twoLocalComp_unitary`), `luEquiv_of_twoLocalComp`, Appendix Lemma 5 (`oneLC_xRotation`), and Appendix Lemma 6 (`twoLC_xRotation`, `twoLC_xRotation_unique`). |
| `PivotOps.lean` | Combinatorial properties of edge pivoting (`pivot_adj`, `pivot_pivot`, `pivot_comm`) and Hadamard unitary implementation on bipartite graph states (`pivot_unitary_general`, `pivot_unitary_bipartite`). |
| `SingleQubitClifford.lean` | Single-qubit Pauli group normalization characterization of `clifford1`, conjugation of stabilizer codes, and preservation of pure stabilizer states under `LCEquiv`. |
| `CliffordEquiv.lean` | Van den Nest–Dehaene–De Moor (2004) Theorem 1 (`exists_lcEquiv_graphState`) and Theorem 2 (`lcEquiv_graphState_iff_lcRelated`). |
| `DiagonalNormalForm.lean` | Support characterization of stabilizer states, existence of information sets for binary linear codes, and diagonal-unitary reduction of LU-equivalences. |
| `BinaryRM.lean` | Binary Reed–Muller codes $\mathrm{RM}(r, m)$ on $\mathbb{F}_2^m$, duality, minimum distance, and affine-subspace indicators. |
| `ReedMullerSmall.lean` | Kasami–Tokura weight-gap theorem (`reedMuller_no_weight_between_d_and_three_halves_d`) and classification of small-weight Reed–Muller codewords (`reedMuller_small_weight_le4`). |
| `UnitalTriorthogonal.lean` | Generator-matrix row space `graphMatrixCode` and the Nezami–Haah classification of unital triorthogonal subspaces of length $1 \le n \le 27$ (`unitalTriorthogonal_classification_le_27`). |
| `ReducedDensity.lean` | Reduced density operators of graph states and invariance of local stabilizer group cardinalities under LU-equivalence. |
| `MinimalSupport.lean` | Minimal-support stabilizer operators and the isolated-$K_2$ characterization (`minimalSupport_structure`, `isolatedK2_iff_minSupp_card2_4`). |
| `SemiClifford.lean` | Semi-Clifford reduction of local unitaries mapping graph states to graph states (`luEquiv_graphState_exists_semiClifford`, `luEquiv_graphState_to_xRot_zRot`). |
| `TriorthogonalBijection.lean` | Appendix Lemma 9 (`notwins_nodeg1`), Lemma 2 (`lemma_matrix`), invariance of `graphMatrixCode` and `Props2to4` under pivoting, and Lemma 3 (`bipartiteTriGraph_quot_equiv_unitalTriorthogonal`). |
| `LUReduction31.lean` | Rational lift, Möbius inversion modulo powers of 2, Reed–Muller descent, and Proposition 2 (`prop_lulc_less_than_31_qubits`). |
| `PivotPreservation.lean` | Appendix Lemma 7 (`pivoting_preserves_properties_odd`, `pivoting_preserves_properties_even`), invariance of `Prop5` under `PivotPermRel` (`prop5_of_pivotPermRel`), and Appendix Lemma 8 (`all_odd_after_pivoting`). |
| `GraphReduction.lean` | Constructive 4-step strong-induction reduction and Lemma 1 (`lemma_reduction`). |
| `MainResults.lean` | Concrete verification of Figures 1–4 and Examples 1–2, `no_bipartite_props2to5_le_27`, Theorem 1 (`thm_lulc26`), and Corollary 1 (`cor_lulc26_stabilizer`). |

## Source-to-Lean Correspondence

All line numbers refer to `main.tex` (`arXiv:2603.25219`). All declarations live in `namespace Papers.arxiv_2603_25219`.

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Figure 1 (`fig:ce27`, l. 292) & Example 1 (ll. 353–355) | `ce27Graph`, `ce27Part`, `ce27_isBipartite`, `ce27_isTwoIncident`, `ce27_twoLocalComp_bottom_clique`, `ce27_luEquiv_twoLocalComp` | `Defs.lean`, `MainResults.lean` |
| Theorem 1 (`thm:lulc26`, ll. 305–307) | `thm_lulc26` | `MainResults.lean` |
| Corollary 1 (ll. 311–313) | `cor_lulc26_stabilizer` | `MainResults.lean` |
| Notations: graph states, gates, LC, pivoting (ll. 325–336) | `graphState`, `hadamard`, `zRot`, `xRot`, `clifford1`, `LUEquiv`, `LCEquiv`, `localComp`, `localCompSet`, `pivot`, `localComp_unitary`, `pivot_unitary_bipartite`, `exists_lcEquiv_graphState`, `lcEquiv_graphState_iff_lcRelated` | `Defs.lean`, `QuantumOps.lean`, `PivotOps.lean`, `CliffordEquiv.lean` |
| Definition 1: 2-incidence (ll. 343–344) | `IsTwoIncident` | `Defs.lean` |
| Definition 2: 2-local complementation (ll. 347–351) | `twoLocalComp` | `Defs.lean` |
| Proposition 1 (ll. 357–359) | `twoLocalComp_unitary`, `luEquiv_of_twoLocalComp` | `TwoLCOps.lean` |
| Proposition 2 (`prop:lulc_less_than_31_qubits`, ll. 363–366) | `prop_lulc_less_than_31_qubits` | `LUReduction31.lean` |
| Lemma 1 (`lemma:reduction`, ll. 374–383, 969–998) | `lemma_reduction` | `GraphReduction.lean` |
| Example 2 (ll. 387–389) & Figure 2 (`fig:ce28`, l. 544) | `ce27_not_props2to4`, `even_card_of_all_odd_deg`, `ce28Graph`, `ce28Part`, `ce28_isBipartite`, `ce28_props2to4`, `ce28_twoLocalComp_bottom_clique`, `ce28_luEquiv_twoLocalComp`, `ce27_recovered_from_ce28` | `Defs.lean`, `MainResults.lean` |
| Matrix $M_G$ & unital triorthogonal subspace (ll. 551–568) | `graphMatrix`, `graphMatrixCode`, `IsUnitalTriorthogonal`, `isUnitalTriorthogonal_graphMatrixCode` | `Defs.lean`, `UnitalTriorthogonal.lean`, `TriorthogonalBijection.lean` |
| Lemma 2 (`lemma:matrix`, ll. 556–563, 1002–1006) | `lemma_matrix` | `TriorthogonalBijection.lean` |
| Lemma 3 (ll. 571–573) | `BipartiteTriGraph`, `PivotPermRel`, `bipartiteTriGraph_quot_equiv_unitalTriorthogonal` | `Defs.lean`, `TriorthogonalBijection.lean` |
| Figure 3 (`fig:candidate16`, l. 661) | `candidate16Graph`, `candidate16Part`, `candidate16_isBipartite`, `candidate16_props2to4`, `candidate16_twoLocalComp_eq_self`, `candidate16_not_prop5` | `Defs.lean`, `MainResults.lean` |
| Figure 4 (`fig:candidate24`, l. 820) | `candidate24Graph`, `candidate24Part`, `candidate24_isBipartite`, `candidate24_props2to4`, `candidate24_twoLocalComp_eq_localComp`, `candidate24_not_prop5` | `Defs.lean`, `MainResults.lean` |
| Classification on $\le 27$ vertices (ll. 548, 825) | `unitalTriorthogonal_classification_le_27`, `no_bipartite_props2to5_le_27` | `UnitalTriorthogonal.lean`, `MainResults.lean` |
| Appendix Lemma 4 (`lemma:angle_is_0`, ll. 858–864) | `angle_is_zero` | `QuantumOps.lean` |
| Appendix Lemma 5 (`lemma:1lc_Xrotation`, ll. 866–881) | `oneLC_xRotation` | `TwoLCOps.lean` |
| Appendix Lemma 6 (`lemma:2lc_Xrotation`, ll. 883–901) | `twoLC_xRotation`, `twoLC_xRotation_unique` | `TwoLCOps.lean` |
| Appendix Lemma 7 (`lemma:pivoting_preserves_properties`, ll. 903–938) | `pivoting_preserves_properties_odd`, `pivoting_preserves_properties_even`, `prop5_of_pivotPermRel` | `PivotPreservation.lean` |
| Appendix Lemma 8 (`lemma:all_odd_after_pivoting`, ll. 941–955) | `all_odd_after_pivoting` | `PivotPreservation.lean` |
| Appendix Lemma 9 (`lemma:notwins_nodeg1`, ll. 957–965) | `notwins_nodeg1` | `TriorthogonalBijection.lean` |
