# Remarks on pairwise comparisons, transition amplitudes, and qubit states

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jean-Pierre Magnot, *"Remarks on pairwise comparisons, transition
amplitudes, and qubit states"* (`arXiv:2605.04092v1`), proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Remarks on pairwise comparisons, transition amplitudes, and qubit states*
- **Author(s)**: Jean-Pierre Magnot
- **Copyright**: Copyright © 2026 Jean-Pierre Magnot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04092 (`arXiv:2605.04092v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, and corollary in Sections 2–5 of
`main21.tex` (`arXiv:2605.04092v1`) is formalized and proved in
`namespace Papers.arxiv_2605_04092` under standard Lean axioms, with no additional axioms or
unproved assumptions. Section 1 (Introduction) and Section 6 (Concluding remarks) are expository.

## Section-to-Module Mapping

| Paper section | Lean module | Main results |
|:--- |:--- |:--- |
| Section 2 (Pairwise comparisons and qubit transition data) | `Papers/arxiv-2605.04092/ComparisonData.lean` | `PairwiseComparisonMatrix`, `MultiplicativePCMatrix`, `PhasePCMatrix`, `isMultiplicativelyTransitive_iff_defect_eq_one`, `rayOfNormalized_eq_iff`, `rayOfNormalized_surjective`, `qubitGramMatrix_{diag,isHermitian,conj_symm,posSemidef,rank_le_two}`, `transitionProbMatrix_{diag,symm,nonneg,le_one}`, `phaseComparisonMatrix` |
| Section 3 (Triangular defects and Bargmann invariants) | `Papers/arxiv-2605.04092/BargmannDefects.lean` | `triangularDefect`, `triangularDefect_{cyclic_left,cyclic_right,swap_last,swap_first,swap_outer}`, `bargmannInvariant`, `bargmannInvariant_rephase_{circle,exp}`, `normalizedBargmannInvariant`, `triangularDefect_eq_normalizedBargmannInvariant`, `triangularDefect_rephase_invariant`, `triangularDefect_eq_one_iff_bargmann_pos`, `bargmannInvariant_eq_norm_mul_triangularDefect` |
| Section 4 (Geometric phase and the Bloch sphere) | `Papers/arxiv-2605.04092/BlochGeometricPhase.lean` | `pancharatnamPhase`, `pancharatnamPhase_eq_arg_triangularDefect`, `pureStateProjector_rank_one`, `pureStateProjector_eq_bloch`, `blochVec_unique`, `blochPoint_eq_iff_ray_eq`, `blochPoint_surjective`, `blochEquiv`, `norm_inner_sq_eq_bloch`, `transitionProbMatrix_eq_bloch`, `bargmannInvariant_eq_bloch`, `arg_triangularDefect_eq_arg_bloch`, `orientedSolidAngle`, `triangularDefect_eq_exp_orientedSolidAngle`, `pancharatnamPhase_eq_neg_orientedSolidAngle_div_two`, `octant_solidAngle_and_pancharatnamPhase` |
| Section 5 (Realizability, incomplete comparisons, and non-unitary aspects) | `Papers/arxiv-2605.04092/RealizabilityAndIncomplete.lean` | `exists_normalized_qubitFamily_gram_eq_iff`, `isPhaseRealizable_iff_exists_gram`, `exists_nonrealizable_phasePCMatrix`, `isPhaseRealizable_of_defect_eq_one`, `supportGraph`, `partialPhaseMatrix`, `partialPhaseComparison_{self,symm}`, `partialTriangularDefect_eq_normalizedBargmannInvariant`, `supportGraph_compl_adj_unique`, `supportGraph_compl_degree_le_one`, `bargmannInvariant_eq_sqrt_transitionProb_mul_triangularDefect`, `intendedDomain_nonorthogonal_qubit_witness`, `intendedDomain_incomplete_qubit_witness` |
| Umbrella export | `Papers/arxiv-2605.04092.lean` | Re-exports all four modules |
