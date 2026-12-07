# Separating Geometry From Interference in Constrained Quantum Optimization

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Separating Geometry From Interference in Constrained Quantum Optimization*
- **Author(s)**: Chinonso Onah, Stuart Hadfield, Kristel Michielsen
- **Copyright**: Copyright © 2026 Chinonso Onah, Stuart Hadfield, Kristel Michielsen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13630 (`arXiv:2607.13630v4`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, lemmas, propositions, theorems, corollaries,
and remarks in `arXiv:2607.13630v4` (Sections 2–5 and Appendices A–D), proved **under standard
Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms and no `sorry`.

The paper's empirical simulation plots and numerical benchmark tables in Sections 5.2–5.3,
Appendix B.3, and Appendix C (Figure 2, comparing numerical scans across graph topologies at
$n = 9, m = 8$; Table 1, tabulating sampled Trotter defects and certified step counts for
$n = m \in \{9, \dots, 25\}$ from the authors' external Zenodo numerical dataset with protocol in
Appendix B.3; and the finite-circuit dense-unitary vs path-enumeration benchmarks in Table 3,
Appendix C `app:sampling-complexity`) are empirical computations outside the formalized scope; all
mathematical diagnostics, definitions, exact known-target sampling identities
(`eq:known-target-exact-success`), and rigorous certification bounds underlying those sections
(`prop:local-product-transport-bounds`, certified depth and exchange-gate count formulas, and
local process infidelity) are formally proved.

All paper-specific declarations live inside `namespace Papers.arxiv_2607_13630`.

## Module Structure

| Module | Paper Section / Appendix | Key Formalized Statements |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_13630.OFMKernel` | Section 2, opening of Section 3 | Multi-register $k$-hot subspaces and product Dicke states (`eq:multi-ecit`, `eq:multi-ecit-cardinality`), OFM kernel (`def:kernel-requirement`) with explicit squared integer-affine + linear-forbid penalty structure, symmetric zero set $\mathcal{F}_0$ and full feasible set $\mathcal{F}$, computable position-based permutation penalty, $O(1)$ block-XY norm bound, depth-$p$ CE–QAOA circuits and one-hot invariance. |
| `Papers.arxiv_2607_13630.SingleBlockAmplitudes` | Section 3.1, Appendix A.2, Section 4.4 | Spectral projector decomposition of the complete-graph block-XY mixer (`eq:complete-graph-projector-decomposition`, `eq:block-mixer-projector-form`), single-block amplitudes (`lem:single-block-xy-amplitudes`), product-kernel factorization (`eq:product-kernel-from-single-block`), closed-form transfer weight (`eq:qn-closed-form`), global optimality of $\beta_\star$. |
| `Papers.arxiv_2607_13630.ShellTransfer` | Section 3.1 | One-layer shell transfer on `TauCeti.hammingSphere`, radial invariance (`lem:shell-transfer-well-defined`), generating function and explicit binomial sum (`prop:shell-transfer-generating`), detailed balance, and exact multilayer shell-transfer recursion and path-weight equivalence (`thm:exact-shell-transfer-recursion`). |
| `Papers.arxiv_2607_13630.PhaseAlignment` | Sections 4.1–4.3, Appendix A.2 | Lattice normalization and OFM penalty phase-arc bridges, exact depth-$p$ path-sum expansion (`lem:exact-path-sum`), angular-cone lower bound (`lem:cone-lower-bound-shell`), phase-aligned amplitude and Born-probability bounds (`thm:phase-aligned-path-sum-lower-bound`), angular-margin bound, pairwise and cyclic root-of-unity cancellation. |
| `Papers.arxiv_2607_13630.ConstructiveSuccess` | Section 4.4, Appendix A.2, Appendix C | Constructive radial-mass amplification (`prop:constructive-radial-mass-lower-bound`), polynomial-shot success certificate (`thm:polynomial-shot-success`), maximal-transport single-cone phase obstruction (`cor:maximal-transport-phase-obstruction`), exact known-target sampling complexity family (`app:sampling-complexity`, `eq:known-target-exact-success`), and a $p = 2$ submaximal-angle witness (`witness_polynomial_shot_success_p_two`). |
| `Papers.arxiv_2607_13630.RadialPushforward` | Appendix B–B.1 | Normalized one-site and product probability kernels and product-measure identification, finite Fubini principle (`lem:fubini-radial-shell`), normalized shell-count recursion (`cor:normalized-shell-count-recursion`), shell-independent normalization (`cor:shell-independent-normalization`, `eq:shell-transfer-total-mass`, `eq:normalized-shell-transfer-gf`), radial pushforward and probability generating function (`prop:shell-transfer-product-pushforward`), column-stochasticity (`cor:normalized-shell-kernel-stochastic`), two-species Poisson–Binomial law and indicator independence (`cor:two-species-poisson-binomial`) on `TauCeti.Probability.poissonBinomialMeasure`. |
| `Papers.arxiv_2607_13630.RadialMarkov` | Appendix B.1, Section 5.1 | Depth-$p$ radial Markov chain, full-history and one-step transition laws, and marginal recursion (`thm:depth-p-radial-markov`), Section 5.1 expectation, variance, Bochner integral bridge, drift fixed point, stationary/reversible bulk law (attained at depth zero and invariant under uniform initialization), and constructive-angle rates. |
| `Papers.arxiv_2607_13630.MixerDiagnostics` | Sections 5.2–5.3, Appendix B.2 | Spectral-norm normalized graph XY mixers, one-site transfer factor, partition lumpability defect (vanishing for $K_n$ on local Hamming partitions), radial phase-marking distributions, normalized local and product kernels, Poisson–Binomial shell profile representation, local quotient spreads and errors. |
| `Papers.arxiv_2607_13630.TrotterCertification` | Section 5.3, Appendix B.2–B.3 | Local-to-product transport certification (`prop:local-product-transport-bounds`), certified Trotter step count, logical exchange depth, exact two-qubit exchange-gate count $m s \binom{n}{2}$, local process infidelity bounds, ideal-mixer vanishing, and $K_4$ witnesses. |
| `Papers.arxiv_2607_13630.ClassicalMapsAndScheme` | Section 5.4, Appendix D | Empirical distributions of problem-dependent classical maps, statistic fibres and penalty-level decompositions (`eq:scheme-alignment-present`, `eq:scheme-alignment-present2`), feasibility repair and raw-vs-repaired success-probability attribution, symbol histograms, contingency matrices, Hamming-distance trace identity $d(x, y) + \mathrm{tr}(N^{(y)}(x)) = m$, duplicate-replacement tour repair with a $4$-city witness. |

### Supporting `PaperLib` Modules

Paper-independent constructions reused across the formalization live in canonical `PaperLib`
leaf modules:

- `PaperLib.Analysis.Complex.ArcConeBound` — angular arcs in $\mathbb{C}$, cone lower bounds for complex sums, and root-of-unity cancellation.
- `PaperLib.InformationTheory.Coding.SpherePacking` — finite Hamming spheres `TauCeti.hammingSphere`, sphere cardinalities, and radial partitions.
- `PaperLib.Probability.Distributions.PoissonBinomialCoupling` — maximal Bernoulli couplings, `poissonBinomialVec` / `TauCeti.Probability.poissonBinomialMeasure` bridge, and permutation-optimized total-variation bounds.
- `PaperLib.Combinatorics.SimpleGraph.CompleteGraphMatching` — edge-chromatic index $\chi'(K_n)$ and explicit matching edge-colorings of complete graphs via patterned starters.
- `PaperLib.LinearAlgebra.QuantumInformation.FixedWeightSubspace` — fixed-Hamming-weight qubit subspaces, one-hot basis kets, $W$-states, and Dicke states.
- `PaperLib.LinearAlgebra.QuantumInformation.ProductOneHot` — multi-register one-hot product spaces and block/product lifted operators.
- `PaperLib.LinearAlgebra.QuantumInformation.XYMixer` — two-qubit XY exchange Hamiltonians, continuous-time unitary evolution, complete-graph XY eigendecomposition, matching-layered Trotterized product mixers, and one-hot column $\ell^1$ bounds.
- `PaperLib.LinearAlgebra.QuantumInformation.QAOA` — diagonal phase unitaries and computational-basis QAOA layer operators.

## Formalization Notes

None.

## Verification

```bash
lake build
lake exe runLinter --no-build
```
