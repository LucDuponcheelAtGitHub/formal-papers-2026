# Stochastic Multilevel Sampling for Inverse Problems via Coarse-Space Identifiability

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, corollaries, and algorithm from *Stochastic Multilevel Sampling for Inverse Problems via Coarse-Space Identifiability* (`arXiv:2611.12667v1`).

## Formalization Notes

None.

All compiled mathematical statements, definitions, and proof steps in
`stochastic_multilevel_sisc.tex` (`arXiv:2611.12667v1`) verified
without mathematical discrepancy.

## Source & Attribution

- **Title**: *Stochastic Multilevel Sampling for Inverse Problems via Coarse-Space Identifiability*
- **Author(s)**: Zichao Wendy Di
- **Copyright**: Copyright © 2026 Zichao Wendy Di (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12667 (`arXiv:2611.12667v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All compiled mathematical statements and proofs in `arXiv:2611.12667v1`, up to `\end{document}` are formalized in `Papers.arxiv_2611_12667` without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Mathematical theory and algorithm**: Every analytical claim in Section 3 (importance-sampled objective/row scaling, correction-batch step-scale invariance, and Algorithm 1 `alg:amls` including local gradient / zero-start LSQR steps and projected Armijo backtracking) and Section 4 (`lem:exact-coarse-decrease`, `thm:coupled-sampled-to-full-transfer`, `as:concentration`, `thm:sampled-to-full-transfer`, `prop:concentration`, `prop:projected-gradient-concentration`, and `prop:projected-candidate-decrease`) is formally proved with non-vacuity witnesses on concrete finite-dimensional problems.
- **Empirical / numerical sections**: The computational experiments, timing/operator-epoch benchmarks, and figure/table diagnostics in Sections 5–6 and the Appendix (CT, periodic deblurring, and MAGPIE ptychography runs) are empirical observations rather than mathematical theorems.

## Module Map

- [`Papers/arxiv_2611_12667.lean`](Papers/arxiv_2611_12667/) — Umbrella module re-exporting all submodules under `Papers.arxiv_2611_12667`.
- [`Defs.lean`](Papers/arxiv_2611_12667/Defs.lean) — Quadratic and linear least-squares objectives, weighted energy norms (`energySq`, `energyNorm`, `invEnergyNorm`), projected coarse quantities, importance-sampled estimators, coarse leverage scores, coherence, importance mismatch, and projected Armijo line-search definitions.
- [`CoarseDecrease.lean`](Papers/arxiv_2611_12667/CoarseDecrease.lean) — Least-squares to quadratic identity, `lem:exact-coarse-decrease`, `thm:coupled-sampled-to-full-transfer`, `as:concentration` (`relativeHessianError` Loewner equivalence), `thm:sampled-to-full-transfer`, and a rank-deficient PSD non-vacuity witness.
- [`SamplingConcentration.lean`](Papers/arxiv_2611_12667/SamplingConcentration.lean) — Importance-sampling scaling and unbiasedness (`eq:importance-objective`, `eq:sample-scaling`), leverage-score sum (`eq:coarse-coherence`, `eq:importance-mismatch`), coarse-space Matrix Chernoff concentration (`prop:concentration`), projected-gradient variance and Markov concentration (`prop:projected-gradient-concentration`), and a joint product-measure witness.
- [`LineSearchAndAlgorithm.lean`](Papers/arxiv_2611_12667/LineSearchAndAlgorithm.lean) — Convex projection properties, positive-rescaling invariance (`eq:correction-batch-scale`, `eq:projected-candidate-set`), conditional unbiasedness and objective-change identities (`eq:projected-linesearch-qh`, `eq:projected-objective-change`, `eq:implemented-line-search`), `prop:projected-candidate-decrease`, and Algorithm 1 (`alg:amls`) with feasibility preservation, Armijo descent, and a non-vacuity witness.
- `## Formalization Notes` — Source discrepancy log (`None.`).
