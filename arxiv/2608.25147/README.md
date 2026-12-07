# Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions at Height Five (`arXiv:2608.25147`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Chenxiao Tian's preprint (`arXiv:2608.25147`, August 2026) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Frankl's Conjecture at Height Four and the Structure of Height-Five Counterexamples* (LaTeX manuscript title: *Frankl's Union-Closed Sets Conjecture: Height Four and Structural Reductions at Height Five*)
- **Author(s)**: Chenxiao Tian
- **Copyright**: Copyright © 2026 Chenxiao Tian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.25147 (`arXiv:2608.25147v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and open structural targets of `arXiv:2608.25147` are formalized in `Papers.arxiv_2608_25147` using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Height four & bottom-element height five (unconditional)**: Theorem 1.1 (`exists_two_mul_memberFreq_gt_of_familyHeight_le_four`, together with `franklUnionClosedFor_of_height_le_four`) establishes Frankl's conjecture for all nonempty finite empty-set-free union-closed families of inclusion-chain height at most `4`, and Corollary 1.2 (`exists_card_le_two_mul_memberFreq_of_empty_mem_of_familyHeight_le_five`, together with `franklUnionClosedFor_of_empty_mem_of_height_le_five`) deduces the classical half-frequency bound for nontrivial finite union-closed families containing `∅` of height at most `5`.
- **Height five structural reductions (conditional on a counterexample, Remark 1.4)**: Theorem 1.3 (`IsMinimalCounterexample.height5_summary` and `exists_height5_summary`) characterizes every minimal empty-set-free counterexample of height at most `5`, if one exists. As noted in Remark 1.4, no unrestricted empty-set-free height-five theorem is claimed by the paper; the two explicit transfer targets — Problem 6.4 (`HasCriticalProjectionTransfer`) and Problem 8.1 (`HasStablePairDefectTarget`) — are formalized as predicates and shown to be incompatible with a minimal counterexample without being assumed in any proof.
- **Canonical carriers**: Core union-closedness, element frequency, occurrence slices, and Frankl abundance properties (`Finset.IsUnionClosed`, `Finset.memberFreq`, `Finset.memSlice`, `Finset.HasAbundantElement`, `Finset.FranklUnionClosedFor`) are imported directly from `PaperLib.Combinatorics.SetFamily.UnionClosed` and `PaperLib.Combinatorics.SetFamily.GeneralizedCoverFree`, with `Set.chainHeight` from `Mathlib.Order.Height`.

## Module Map

- `Papers/arxiv_2608_25147.lean` — Root umbrella module exporting all submodules below.
- `Papers/arxiv_2608_25147/Defs.lean` — Core set-family/chain-height definitions and Section 2 (Lemmas 2.1–2.4, Proposition 2.5, Remark 2.6, Lemma 2.7 / parity identity, Remark 2.8, and `Fin 3` sanity witness).
- `Papers/arxiv_2608_25147/HeightFour.lean` — Section 3, Lemma 3.1 (height-two extremal bound and uniqueness), Theorem 1.1, Corollary 1.2, and concrete height-`4`/height-`5` witnesses.
- `Papers/arxiv_2608_25147/CoatomsTrace.lean` — Sections 4–5: critical coatoms (Theorem 4.1), critical-pair dichotomy (Theorem 4.2), missing-coordinate coatoms (Lemma 5.1), three-trace normal form (Theorem 5.2), and three-layer closure/counting identities (Proposition 5.3).
- `Papers/arxiv_2608_25147/Projection.lean` — Section 6: coordinate-deletion projection (Lemma 6.1), matching counts and projection witness (Proposition 6.2), `c_p ≥ 3` rigidity (Corollary 6.3), critical projection transfer (Problem 6.4), and nonfull-pair localization (Proposition 6.5).
- `Papers/arxiv_2608_25147/JoinCover.lean` — Section 7.1: join-irreducibles, critical join-cover number `ρ_c(ℱ)` (Definition 7.1), a priori bounds `3 ≤ ρ_c(ℱ) ≤ 5` (Proposition 7.2), unified Boolean-fiber saturation API for `s = 4, 5` (Lemma 7.4), and nonprivate support lower bound `|σ(u)| ≥ 2` (Lemma 7.5).
- `Papers/arxiv_2608_25147/FiveCoverRigidity.lean` — Sections 7.2–7.3: residual support multihypergraph identities, `5`-regularity, excess `E = d - 3R - 2 ≥ 0`, `P ≥ d + 2R + 3`, two-support incidence bounds, and Lemma 7.6 (`|σ(u)| = 2`, `R ≥ 7`).
- `Papers/arxiv_2608_25147/FourCoverNormal.lean` — Section 7.6: stable pairs and the one-coordinate normal form for nonfull four-covers (Theorem 7.8) plus the `ρ_c(ℱ) = 4` dichotomy.
- `Papers/arxiv_2608_25147/FiveCoverExclusion.lean` — Sections 7.4–7.5 and Theorem 7.3: residual degree lower bound `d ≥ 4R + 4` (Lemma 7.7), global nonprivate incidence upper bound, Cauchy–Schwarz convexity contradiction, and `ρ_c(ℱ) ∈ {3, 4}`.
- `Papers/arxiv_2608_25147/BranchesAndSummary.lean` — Section 8 remaining height-five branches `(A)`/`(B)`/`(C)`, stable-pair defect transfer (Problem 8.1), Theorem 1.3 (`(i)`–`(vii)`), `Finset.FranklUnionClosedFor` corollaries, and non-vacuity witnesses.
