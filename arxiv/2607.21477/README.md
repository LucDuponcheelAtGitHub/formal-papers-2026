# An Optimal Analysis of the Product Test (`arXiv:2607.21477`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jacob Beckey, Fernando Granha Jeronimo, and Pei Wu, *An Optimal Analysis of the Product Test* (`arXiv:2607.21477`). All definitions, lemmas, propositions, theorems, corollaries, and remarks in the paper are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *An Optimal Analysis of the Product Test*
- **Author(s)**: Jacob Beckey, Fernando Granha Jeronimo, Pei Wu
- **Copyright**: Copyright © 2026 Jacob Beckey, Fernando Granha Jeronimo, Pei Wu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.21477 (`arXiv:2607.21477v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2607_21477` and are exported via `Papers/arxiv_2607_21477.lean`:

- `Papers/arxiv_2607_21477/CappedSimplex.lean` — Section 3 (`sec:capped`): capped collision probability `s(ω)` (`def:s`), greedy capped-simplex optimizer (`lem:capped-simplex`), piecewise quadratic formulas, and the capped refinement inequality (`lem:refinement`).
- `Papers/arxiv_2607_21477/Defs.lean` — Section 2 (`sec:prelim`) and Section 7 two-state identities: multipartite product states, SWAP test (`def:swap-test`), product test (`def:product-test`), reduced density matrices and purity formulas (`lem:purity-formula`, `eq:cross-product-test-formula`, `eq:hm-cross-cs`), closest-product overlap `Overlap_n` (`def:overlap`), and dimension-free worst-case curves `PT_n(ω)` and `PT_n^≤(ω)` (`def:worst-case`).
- `Papers/arxiv_2607_21477/Bipartite.lean` — Finite-dimensional Schmidt decomposition (`exists_schmidt_decomposition`) and bipartite characterization of `Overlap_2` and `PT_2` (`lem:bipartite`).
- `Papers/arxiv_2607_21477/MainCurve.lean` — Sections 1, 4, 5, and 6: explicit bipartite extremizing family (`eq:extremizer`) and lower bound (`prop:lower`), sharp first-SWAP reduction (`lem:first-swap`), branch-overlap constraint (`lem:branch-overlap`), inductive upper bound (`prop:upper`), exact all-regimes product-test curve (`thm:main-intro`), small-overlap limit (`cor:small-overlap`), and at-most-overlap version (`cor:at-most`).
- `Papers/arxiv_2607_21477/Consequences.lean` — Section 8 (`sec:consequences`): pure-state trace-distance formula, trace-distance soundness `PT_n(|ψ⟩) ≤ (1 + s(1 - δ²)) / 2`, high-overlap simplification `1 - δ² + δ⁴` for `0 ≤ δ ≤ 1 / √2`, reciprocal points `PT_n(1 / d) = (1 + 1 / d) / 2`, and evaluation on maximally entangled states.
- `Papers/arxiv_2607_21477/HarrowMontanaro.lean` — Section 7 (`sec:qma-collapse`) operator-level and mixed-state analysis: exact and sharp linear rejection bounds (`eq:hm-rejection-exact`, `eq:hm-rejection-linear`), pure-state continuity estimate, separability (`IsSeparableOp`) of `Π_H`, `Π_{Prod, k}`, and `M_HM`, completeness and mixed-state soundness (`prop:hm-improved-parameter`), and Remarks 7.1–7.2.
- `Papers/arxiv_2607_21477/HarrowMontanaroCircuitDefs.lean`, `Papers/arxiv_2607_21477/HarrowMontanaroCircuitStages.lean`, and `Papers/arxiv_2607_21477/HarrowMontanaroCircuit.lean` — Section 7 (`prop:hm-improved-parameter`, `eq:hm-improved-inclusion`) complexity-class formalization: `PromiseQMAk` (`QMA_m(k)_{σ,c}`), polynomial-time uniform two-Merlin simulator circuit family `hmSimulatorFamily`, stage-by-stage exact quantum semantics, exact accepting-operator equality and separability across the two Merlins, `hm_improved_inclusion`, and concrete non-degenerate joint-hypothesis non-vacuity witnesses.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_21477` |
| :--- | :--- |
| Theorem 1.1 (`thm:main-intro`, Eqs. `eq:main-intro`, `eq:main-piecewise-intro`, `eq:main-piece-m-intro`, lines 261–275) | `exact_product_test_curve`, `exact_product_test_curve_closed`, `exact_product_test_curve_piece`, `exists_bipartite_extremizer` |
| Corollary 1.2 (`cor:small-overlap`, lines 279–288) | `small_overlap_limit`, `ptWorstCase_bounds` |
| Definition 2.1 (`def:swap-test`, lines 400–410) | `swapMatrix`, `symProjMatrix`, `swapTestPOVM`, `swapOp`, `symProj`, `swapTestProb`, `swapTestProb_eq` |
| Definition 2.2 (`def:product-test`, lines 412–422) | `productTestProjMatrix`, `productTestProj`, `productTestPOVM`, `productTestProb`, `productTestProb_one` |
| Lemma 2.3 (`lem:purity-formula`, lines 424–429) | `reducedDensityMatrix`, `productTestProb_eq_sum_purity` |
| Definition 2.4 (`def:overlap`, lines 455–463) | `productOverlap`, `exists_productOverlap_eq`, `productOverlap_one` |
| Definition 2.5 (`def:worst-case`, lines 465–478) | `ptWorstCase`, `ptWorstCaseLe` |
| Lemma 2.6 (`lem:bipartite`, lines 481–496) | `exists_schmidt_decomposition`, `bipartite_overlap_eq_max`, `bipartite_productTestProb_eq` |
| Definition 3.1 (`def:s`, lines 518–525) | `cappedCollisionProb` |
| Lemma 3.2 (`lem:capped-simplex`, lines 592–598) | `cappedOptimizerLen`, `cappedOptimizer`, `cappedCollisionProb_eq`, `cappedCollisionProb_mono`, `cappedCollisionProb_le` |
| Lemma 3.4 (`lem:refinement`, lines 627–636) | `capped_refinement_ineq` |
| Proposition 4.1 (`prop:lower`, Eq. `eq:extremizer`, lines 655–669) | `extremizerBipartite`, `exists_bipartite_extremizer`, `ptWorstCase_lower_bound`, `ptWorstCaseLe_lower_bound` |
| Lemma 5.1 (`lem:first-swap`, Eq. `eq:first-swap-reduction`, lines 693–701) | `first_swap_reduction` |
| Lemma 5.3 (`lem:branch-overlap`, lines 749–760) | `branch_overlap_constraint` |
| Proposition 6.1 (`prop:upper`, lines 788–793) | `productTestProb_le_capped_curve` |
| Corollary 6.2 (`cor:at-most`, lines 845–854) | `ptWorstCaseLe_eq`, `productTestProb_le_of_overlap_le` |
| Eqs. `eq:hm-rejection-exact`, `eq:hm-rejection-linear` & tightness (lines 869–880) | `productTest_reject_ge_exact`, `productTest_reject_ge_linear`, `sub_cappedCollisionProb_piece`, `maxEntangled_reject_eq` |
| Eqs. `eq:cross-product-test-formula`, `eq:hm-cross-cs` (lines 912–928) | `productTestProbTwo`, `productTestProbTwo_eq_sum_trace`, `productTestProbTwo_le_sqrt`, `productTestProbTwo_le_avg` |
| Pure-state continuity & separability (lines 945–975) | `abs_re_trace_pureState_sub_le_sqrt`, `IsSeparableOp`, `isSeparableOp_symProjMatrix`, `isSeparableOp_productTestProjMatrix`, `hmAcceptOperator`, `isSeparableOp_hmAcceptOperator` |
| Proposition 7.1 (`prop:hm-improved-parameter`, Eq. `eq:hm-improved-inclusion`, lines 882–898) | `IsQMAkVerifier`, `PromiseQMAk`, `hmSimulatorFamily`, `hmSimulatorFamily_acceptProb_eq`, `hmSimulatorAcceptMatrix`, `hmSimulatorFamily_acceptOp_eq_and_separable`, `hm_completeness_pure`, `hm_soundness_pure`, `hm_soundness_mixed`, `hm_improved_inclusion` |
| Remark 7.2 (Collapse constants, lines 977–987) | `hm_soundness_inv_q`, `hm_soundness_nonperfect_completeness` |
| Remark 7.3 (Keeping the full exact curve, lines 989–1004) | `exactRejectionCurve`, `exactRejectionCurve_one`, `hm_soundness_exact_curve_pure`, `hm_soundness_exact_curve_mixed` |
| Section 8 (`sec:consequences`, lines 1007–1045) | `traceDistance_pureState_eq`, `productTestProb_le_of_traceDistance_ge`, `half_one_add_cappedCollisionProb_traceDistance_small`, `ptWorstCase_inv_nat`, `maxEntangled_overlap_and_productTestProb` |
| Non-degenerate non-vacuity witnesses | `witness_exact_product_test_curve_bell`, `witness_hm_improved_inclusion_nontrivial` |

## Upstream Library Reuse

This formalization builds directly on canonical quantum information and quantum complexity carriers from `Cslib`, `CslibFrontier`, and `Mathlib`:

- **Quantum states, density matrices, and measurements (`CslibFrontier.Foundations.Quantum.*`)**: `Cslib.Quantum.Qubits`, `ket`, `pureState`, `prodState`, `maxEntangled`, `partialTraceRight`, `IsDensityMatrix`, `POVM`, `POVM.densityProb`, `traceDistance`, `rootFidelity`, `traceNorm`, and `POVM.abs_sum_densityProb_sub_le_traceDistance`.
- **Uniform quantum circuits and complexity (`CslibFrontier.Complexity.*`, `Cslib.Complexity.*`)**: `Cslib.Complexity.PromiseProblem`, `Cslib.Quantum.UniformVerifierFamily`, `acceptProb`, `acceptOp`, `Circuit`, `GateCode`, `hadamardCodes`, `embedState`, `blockEmb`, `inputState`, `accepting`, `measureProb`, `Cslib.BitString.block`, `Cslib.BitString.blocksEquiv`, and `Turing.MultiTapeTM.ComputableInPolyTime`.
- **Linear algebra and analysis (`Mathlib.*`)**: `EuclideanSpace ℂ`, `Matrix.PosSemidef`, `Matrix.IsHermitian.eigenvectorBasis`, `Matrix.kroneckerMap`, `Orthonormal`, `CFC.sqrt`, and `Filter.Tendsto`.
