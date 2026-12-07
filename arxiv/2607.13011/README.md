# Testing the Independent Set Property in Hypergraphs (`arXiv:2607.13011`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Elena Grigorescu, Shreya Nasa, and Cameron Seth, *"Testing the Independent Set Property in Hypergraphs"* (`arXiv:2607.13011`, 2026), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

All declarations live in `namespace Papers.arxiv_2607_13011` and reuse canonical upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.IsStrongIndep`, `TauCeti.UniformHypergraph.induce`, `TauCeti.UniformHypergraph.degree`, `TauCeti.Probability.hypergeometricMeasure`, and `Finset.map_card_inter_uniformOn_powersetCard`).

## Source & Attribution

- **Title**: *Testing the Independent Set Property in Hypergraphs*
- **Author(s)**: Elena Grigorescu, Shreya Nasa, Cameron Seth
- **Copyright**: Copyright © 2026 Elena Grigorescu, Shreya Nasa, Cameron Seth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13011 (`arXiv:2607.13011v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2607_13011/Defs.lean` — Core property-testing definitions (`HasRhoIndepSet`, `IsFarFromRhoIndep`, `sampleAcceptProb`, `IsRhoIndepTester`, `naturalIndepAccept`), non-triviality upper bounds on `ε`, and **Standard Averaging Bound** (`standardAveragingBound`).
- `Papers/arxiv_2607_13011/HypergeometricBounds.lean` — **Lemma 2** (`hypergeometric_chernoff_upper`), Cantelli inequalities (`hypergeometric_cantelli_upper`, `hypergeometric_cantelli_lower`), fourth central moment bound (`hypergeometric_fourth_central_moment_le`), universal completeness anticoncentration (`hypergeometric_ge_floor_mean_ge_one_sixteenth`), and non-asymptotic hypergeometric upper-tail anticoncentration (`hypergeometric_upper_tail_lower_bound`).
- `Papers/arxiv_2607_13011/ContainerAlgorithm.lean` — **Algorithm 1** (`innerLoop`, `cappedMaxDeg`, `bestCappedSubset`, `containerState`, `containerFingerprint`, `containerSet`), chain invariants (`containerState_invariants`), **Uniqueness of Containers** (`containerSet_containerFingerprint_eq`), **Claim 1** (`innerLoop_card_edges_le`), and **Maximum Degree Bound** (`max_degree_le_of_containerSet`).
- `Papers/arxiv_2607_13011/ContainerLemma.lean` — Harmonic bound (`harmonic_le_log_add_seven_tenths`) and **Lemma 1 (New Container Lemma)** (`newContainerLemma_of_nat_mul` for integer `ρ n` and `newContainerLemma` for general real `ρ ∈ (0, 1)`).
- `Papers/arxiv_2607_13011/UpperBound.lean` — Subset-intersection hypergeometric bridge, double-counting union bound (`sampleProb_exists_fingerprint_le`), completeness (`naturalTester_completeness`), small-`ε` soundness (`naturalTester_soundness_core`), and **Theorem 1** (`sampleComplexity_upperBound`).
- `Papers/arxiv_2607_13011/LowerBound.lean` — Langberg's planted-IS hypergraph (`plantedIndepHypergraph`), **Appendix A Part 1** (`plantedIndepHypergraph_isFarFromRhoIndep`), **Remark 1** (`containerLemma_tightness_example`), sharp repaired **Appendix A lower bounds** (`appendix_lowerBound_repaired`, `appendix_lowerBound_repaired_general`), and concrete non-vacuity witnesses (`nonvacuity_witness_graph_fin6`, `nonvacuity_witness_hypergraph3_fin6`).
- `Papers/arxiv_2607_13011/AppendixCounterexamples.lean` — Unconditional counterexamples (`appendix_construction_prob_lt_exp_neg_half`, `appendix_literal_counterexample_near_one`) supporting the Appendix A formalization notes below.

## Correspondence with Source Claims (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_13011` | Notes |
| :--- | :--- | :--- |
| Property definitions (`main.tex:137-140`) | `HasRhoIndepSet`, `IsFarFromRhoIndep`, `sampleAcceptProb`, `IsRhoIndepTester`, `naturalIndepAccept` | Exact formalization on `TauCeti.UniformHypergraph` |
| Algorithm 1 & chain properties (`main.tex:256-291`) | `innerLoop`, `cappedMaxDeg`, `bestCappedSubset`, `containerState`, `containerFingerprint`, `containerSet`, `containerState_invariants` | Tie-breaking via `LinearOrder V` and `Colex` |
| Uniqueness of Containers (compiled Proposition 1, `main.tex:294-301`) | `containerState_containerFingerprint_eq_of_le`, `containerSet_containerFingerprint_eq`, `containerFingerprint_idem` | Proved for all `q = r + 1 ≥ 2` and all independent sets `I` |
| Standard Averaging Bound (compiled Proposition 2, `main.tex:305-320`) | `standardAveragingBound_on`, `standardAveragingBound` | Exact strict averaging inequality |
| Claim 1 (`main.tex:342-348`) | `innerLoop_card_edges_le` | Explicit `ρ n < 2 (M - r)` form of Footnote 3 (`q = o(ρ n)`) |
| Maximum Degree Bound (compiled Proposition 3, `main.tex:324-391`) | `max_degree_le_of_containerSet` | All `(≤ cap)`-induced subhypergraphs of `H[C_t(I)]` |
| Lemma 1 (`main.tex:397-464`) | `newContainerLemma_of_nat_mul`, `newContainerLemma` | Exact `e^(-8) ρ^(q-1) / (q-1)!` threshold |
| Remark 1 (`main.tex:466-473`) | `containerLemma_tightness_example` | All `ρ ∈ (0, 1)`; both `t < 1 / (2 ρ)` and `t ≥ 1 / (2 ρ)` regimes on Langberg's hypergraph |
| Remark 2 (`main.tex:475-498`) | *(informal discussion)* | Heuristic comparison with standard hypergraph containers (no formal theorem statement) |
| Lemma 2 (`main.tex:505-509`) | `hypergeometric_chernoff_upper` | Unconditional proof via hypergeometric factorial moments |
| Theorem 1 (`main.tex:158-161, 511-543`) | `naturalTester_completeness`, `naturalTester_soundness_core`, `sampleComplexity_upperBound` | Explicit constant `4096 e^18`, completeness `≥ 1/16`, soundness `≤ 1/32` |
| Appendix A Proposition (compiled Proposition 4, `main.tex:560-615`) | `plantedIndepHypergraph_isFarFromRhoIndep`, `appendix_lowerBound_repaired`, `appendix_lowerBound_repaired_general` | Repaired (see `## Formalization Notes` below) |

## Formalization Notes

1. **Quantitative discrepancies and sharp repairs in Appendix A (compiled Proposition 4, `main.tex:560-571`)**: Part 1 (`ε`-farness of Langberg's planted-IS hypergraph, `main.tex:574-600`) and the intended asymptotic sample-complexity lower bound `Ω(ρ^(2q-1) / ((q-1)!^2 ε^2))` (for `ρ` bounded away from `1`) hold as intended, while two literal claims in the proposition statement fail:
   - **Probability threshold `e^(-1/2)` (`main.tex:568`)**: The proposition asserts acceptance probability at least `e^(-1/2) ≈ 0.6065` at `s = ρ^(2q-1) / (8 (q-1)!^2 ε^2)`, whereas the proof (`main.tex:608-612`) argues only a positive constant lower bound `≥ 1 / 20`. On the paper's exact planted-independent-set construction `H = plantedIndepHypergraph (r + 1) A` (`main.tex:574-580`) with `|A| ≤ (1 - 4 r! ε / ρ^(r+1)) ρ n` and `s = ⌊ρ^(2r+1) / (8 (r!)^2 ε^2)⌋₊`, Cantelli's inequality proves that the probability is strictly below `e^(-1/2)` (in fact `≤ 8 / 23`), formalized in `Papers.arxiv_2607_13011.appendix_construction_prob_lt_exp_neg_half` (`Papers/arxiv_2607_13011/AppendixCounterexamples.lean`).
   - **Behavior as `ρ → 1` (`main.tex:561-570`)**: The proposition lists `ε ≪ ρ^q / (2 q!)`, `ρ^(2q-1) / ε^2 ≪ n`, and `q^2 ≪ ρ n` without keeping `ρ` bounded away from `1` (or including a `(1 - ρ)` factor in `s`). When `1 - ρ` is sufficiently small relative to `ε^2`, all three `≪` conditions hold by an arbitrarily large ratio `M > 0`, yet `(1 - ρ) s < 1`, forcing any `ρ s`-independent set in an `s`-sample `S` to equal `S`, which occurs with probability `< 1 / 20 < e^(-1/2)` for every `ε`-far graph (`Papers.arxiv_2607_13011.appendix_literal_counterexample_near_one`).
   - **Sharp repairs**: `Papers.arxiv_2607_13011.appendix_lowerBound_repaired` proves the Appendix A lower bound at the paper's exact sample size `s = ⌊ρ^(2q-1) / (8 (q-1)!^2 ε^2)⌋₊` under explicit non-asymptotic bounds and `ρ ≤ 1 / 2`, obtaining probability `≥ (3 / 20) * exp (-25)` via `hypergeometric_upper_tail_lower_bound`. `Papers.arxiv_2607_13011.appendix_lowerBound_repaired_general` extends this to **all** `ρ ∈ (0, 1)` by restoring the exact `(1 - ρ)` variance factor in `s = ⌊ρ^(2q-1) (1 - ρ) / (8 (q-1)!^2 ε^2)⌋₊`.

2. **Explicit non-asymptotic regime thresholds in Lemma 1 (`main.tex:397-464`) and Remark 1 (`main.tex:466-473`)**:
   - The paper's standing assumptions `q = o(ρ n)` (Footnote 3, `main.tex:357`), `ε < e^(-8) ρ^(q-1) / (q-1)!` (`main.tex:461`), and ignoring integer rounding (`main.tex:514`) are instantiated explicitly in `newContainerLemma_of_nat_mul` (when `ρ n ∈ ℕ`, requiring only `2 q ≤ ρ n` and `ε < e^(-8) ρ^(q-1) / (q-1)!`) and in `newContainerLemma` (for arbitrary real `ρ ∈ (0, 1)` with `cap = ⌈ρ n⌉₊`, instantiating the asymptotic regime and rounding slack as `100 q ≤ ρ n` and `400 ρ^(q-2) / (ε (q-2)!) ≤ n`).
   - `containerLemma_tightness_example` (Remark 1) holds for **all** `ρ ∈ (0, 1)` under the explicit `q = o(ρ n)` instantiation `10 q ≤ ρ n` (together with `q δ ≤ 1` and `q ≤ δ ρ n / 4` from Appendix A Part 1).
   - **Theorem 1** (`sampleComplexity_upperBound`) requires **none** of these extra regime bounds: small `n` is handled directly by full inspection (`s = n`), and when `testerSampleSize < n` all regime conditions follow automatically.

3. **Tester completeness and soundness constants in Theorem 1 (`main.tex:139, 158-161, 511-543`)**: Following the paper's formal definition of an `ε`-tester (`δ > γ > 0`, `main.tex:139`) and its convention ignoring sample-size rounding (`main.tex:514`, formalized via `⌊ρ |S|⌋₊` in `naturalIndepAccept`), `sampleComplexity_upperBound` proves `IsRhoIndepTester` with explicit constants `δ = 1 / 16 > 1 / 32 = γ > 0` (`naturalTester_completeness` and `naturalTester_soundness_core`). Here completeness `≥ 1 / 16` is proved elementarily from the hypergeometric fourth-central-moment bound (`hypergeometric_ge_floor_mean_ge_one_sixteenth`) rather than the proof sketch's `1 / 2` median claim (`main.tex:516`), which without floor rounding fails when `ρ s ∉ ℤ` and with floor rounding invokes deeper real-rootedness and Poisson-binomial median theory; per Footnote 1 (`main.tex:139`), any constants `δ > γ > 0` suffice for Theorem 1.
