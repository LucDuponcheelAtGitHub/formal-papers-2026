# Random sets are close to low-discrepancy sets (`arXiv:2607.12263v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Gleb Smirnov and Roman Vershynin**, *"Random sets are close to
low-discrepancy sets"*, [`arXiv:2607.12263v1`](https://arxiv.org/abs/2607.12263) (`v1`).

## Source & Attribution

- **Title**: *Random sets are close to low-discrepancy sets*
- **Author(s)**: Gleb Smirnov, Roman Vershynin
- **Copyright**: Copyright © 2026 Gleb Smirnov, Roman Vershynin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.12263 (`arXiv:2607.12263v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Formalizes unconditionally (`0` `sorry`s, `0` unproved `Prop` hypotheses) all definitions, lemmas, propositions, and theorems of `arXiv:2607.12263v1` (Proposition 1, Lemma 1, Proposition 2, Lemma 2, Theorem 2, Lemma 3, Lemma 4, Proposition 3, and Theorem 1), culminating in **Proposition 3** (`proposition_sparse_approximation`) and **Theorem 1** (`theorem_random_sets_close_to_low_discrepancy` and `theorem_random_sets_close_to_low_discrepancy_iid`). All underlying results—including online Fisher-information partial coloring (`PaperLib.Discrepancy.onlineFisherPartialColoring` in `PaperLib.Combinatorics.Discrepancy.CosineGroundMeasure` and `PaperLib.Combinatorics.Discrepancy.OnlinePartialColoring`), iterated full coloring and thinning (`PaperLib.Combinatorics.Discrepancy.FisherPartialColoring` and `IteratedThinning`), probabilistic couplings, randomized integral transform uniformization, dyadic tree decompositions, boundary slice counts, and VC empirical-process star-discrepancy bounds (`PaperLib.Probability.EmpiricalProcess.LowerOrthantVC`)—are proved from Mathlib under standard Lean axioms.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses:** None (`Discrepancy.OnlineFisherPartialColoring` is proved unconditionally in `PaperLib.Discrepancy.onlineFisherPartialColoring`).

## Module Map

| Source Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root export | [`Papers/arxiv_2607_12263.lean`](Papers/arxiv_2607_12263/) | Re-exports all modules below |
| Section 3 (`\label{lem:depoissonization}`, `\eqref{eq:coupling-distance}`, `\eqref{eq: slice count}`) | [`BinomialCoupling.lean`](Papers/arxiv_2607_12263/BinomialCoupling.lean) | `fixedCardSubsetMeasure`, `Discrepancy.bernoulliSubsetMeasure`, `bernoulli_fixedSize_coupling_symmDiff_eq`, `bernoulli_fixedSize_coupling`, `integral_sup'_binomial_count_le` |
| Section 1.4, Section 2, & Section 3 | [`SparseFamilies.lean`](Papers/arxiv_2607_12263/SparseFamilies.lean) | `IsSparseFamily`, `proposition_partial_coloring`, `lemma_full_coloring`, `proposition_iterated_thinning`, `bernoulli_sparse_selection`, `sparse_families_discrepancy` |
| Section 4 (`\label{lem:uniformization}`, `\eqref{eq: anchored box}`, `\eqref{eq: integral transform}`) | [`Uniformization.lean`](Papers/arxiv_2607_12263/Uniformization.lean) | `unitCube`, `anchoredBox`, `marginalCdf`, `randomizedIntegralTransform`, `uniformization_general_ae_anchoredBox_iff` |
| Section 4 (`\eqref{eq: discrepancy def}`–`\eqref{eq: discrepancy decomposed}`) | [`DyadicSlices.lean`](Papers/arxiv_2607_12263/DyadicSlices.lean) | `dyadicBoxes`, `latticeBox`, `sliceBox`, `maxSliceCount`, `exists_dyadicBoxes_latticeBox_indicator_eq`, `anchoredBox_approx_latticeBox_slices`, `expected_max_slice_count_le` |
| Section 4 (`\eqref{eq: L}`–`\eqref{eq: discrepancy decomposed}`) | [`SparseApproximationSetup.lean`](Papers/arxiv_2607_12263/SparseApproximationSetup.lean) | `anchoredBoxSubsampleDiscrepancy`, `supAnchoredBoxSubsampleDiscrepancy`, `sparseApproxConst`, `supAnchoredBoxSubsampleDiscrepancy_le_of_dyadic`, `sparse_approx_algebraic_bound`, `kernel_fubini_aux` |
| Section 4, Proposition 3 | [`SparseApproximation.lean`](Papers/arxiv_2607_12263/SparseApproximation.lean) | `proposition_sparse_approximation` |
| Section 4 | [`CubeEmbedding.lean`](Papers/arxiv_2607_12263/CubeEmbedding.lean) | `realToUnit`, `unitToReal`, `vecToCube`, `cubeToVec`, `mainTheoremConst`, `small_budget_algebraic_bound`, `large_budget_algebraic_bound` |
| Section 1, Theorem 1 | [`MainResult.lean`](Papers/arxiv_2607_12263/MainResult.lean) | `theorem_random_sets_close_to_low_discrepancy`, `theorem_random_sets_close_to_low_discrepancy_iid` |
