# Formalization of *Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Pachara Sawettamalya and Huacheng Yu,
*Gap-Majority Lemmas in Communication Complexity* (`arXiv:2607.07396`).

All definitions, intermediate lemmas, main results, applications, and non-vacuity witnesses live in
`namespace Papers.arxiv_2607_07396` and are exported via `Papers/arxiv_2607_07396.lean`.

## Source & Attribution

- **Title**: *Gap-Majority Lemmas in Communication Complexity*
- **Author(s)**: Pachara Sawettamalya, Huacheng Yu
- **Copyright**: Copyright © 2026 Pachara Sawettamalya, Huacheng Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07396 (`arXiv:2607.07396v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2607_07396.*`) | Module |
| :--- | :--- | :--- | :--- |
| Fact 2.1 (Conditional variance identity & monotonicity) | `2-prelim.tex:14-17` | `condVar_eq_sub`, `condVar_le_var` | `CondVar.lean` |
| Proposition 2.2 (Rectangle factorization & conditional independence) | `2-prelim.tex:38-40` | `CommProtocol.rectangle_factorization_obs`, `CommProtocol.rectangle_factorization_round`, `CommProtocol.rectangle_condMutualInfo_obs`, `CommProtocol.rectangle_condMutualInfo_round` | `Protocol.lean` |
| Fact A.1 (Gaussian-tail / anticoncentration bound) | `A-gapmaj_var_lb.tex:57-59` | `tailgaussian_asymptotic` | `VarianceBound.lean` |
| Lemma 3.2 (Gap-majority implies low observer variance) | `3x1_GapMAJ_pf_sketch.tex:27-32` | `gapmaj_then_low_variance` | `VarianceBound.lean` |
| Lemma 3.5 (Gap-majority implies low round-observer variance) | `3x2-GapMAJ_Rd_pf_sketch.tex` | `gapmaj_then_low_variance_1way` | `VarianceBound.lean` |
| Claims 4.1–4.3 & Lemma 4.4 (Information & variance decomposition for unbounded rounds) | `4-variance.tex` | `infoCost_decompLeft_add_decompRight_le`, `obsVar_decompLeft_exact`, `obsVar_decompRight_exact`, `obsVar_decomp_exact_le`, `one_step_decomp` | `DirectSum.lean` |
| Lemma 3.3 (Direct-sum theorem for observer variance) | `3x1_GapMAJ_pf_sketch.tex:35-40` | `direct_sum_obsVar` | `DirectSum.lean` |
| **Theorem 1.3** (Gap-Majority Lemma) | `1x1-main_results.tex:16-19` | `gap_majority_lemma` | `DirectSum.lean` |
| **Corollary 1.5** (Good additive approximation implies single-instance bias) | `1x2-implications.tex:14-16` | `good_approx_lemma` | `DirectSum.lean` |
| Claims 5.1–5.2 & Lemma 5.3 (Round-preserving one-step decomposition) | `5-variance-1way.tex:72-160` | `infoCost_decompInit_add_decompLast_le`, `obsVarRound_decompInit_add_bobVarRound_decompLast_le`, `one_step_decomp_round` | `DirectSumRound.lean` |
| Lemma 3.6 (Round-preserving direct-sum theorem) | `3x2-GapMAJ_Rd_pf_sketch.tex` | `direct_sum_round` | `DirectSumRound.lean` |
| **Theorem 1.4** (Round-Preserving Gap-Majority Lemma) | `1x1-main_results.tex:36-39` | `round_gap_majority_lemma` | `DirectSumRound.lean` |
| **Corollary 1.6** (Round-preserving good approximation lemma) | `1x2-implications.tex:18-20` | `good_approx_lemma_round` | `DirectSumRound.lean` |
| **Theorem 6.2** (Unique Set-Disjointness information lower bound) | `6-lower_bounds.tex:17-19` | `disj_info_lb` | `DisjointnessLB.lean` |
| **Theorem 6.4** (Fixed-Weight Indexing one-way information lower bound) | `6-lower_bounds.tex:29-32` | `ind_info_lb` | `IndexingLB.lean` |
| **Theorem 6.6** (Gap-Hamming linear communication & information lower bound) | `6x1-gap_hamming.tex:21-24` | `gap_hamming_info_lb`, `gap_hamming_comm_lb`, `gap_hamming_ecomplexity_lb` | `GapHamming.lean` |
| Claim 6.9 (One-way communication lower bound for problem `P`) | `6x2-triangle_counting.tex:29-35` | `claim_pi_lb` | `TriangleGraph.lean` |
| Claim 6.10 (Streaming triangle counting reduction to problem `P`) | `6x2-triangle_counting.tex:47-53` | `claim_pi_correct` | `TriangleCounting.lean` |
| **Theorem 6.8** (Single-pass streaming triangle counting space lower bound) | `6x2-triangle_counting.tex:13-15` | `triangle_counting_space_lb` | `TriangleCounting.lean` |

## Non-Vacuity Witnesses

`Papers/arxiv_2607_07396/Witnesses.lean` provides unconditional, non-degenerate, joint-hypothesis
non-vacuity witness theorems instantiating every headline result on concrete finite communication
protocols and streaming algorithms:

- `witness_gap_majority_and_round` (Theorems 1.3 & 1.4 on `Bool × Bool`, `n = 2`)
- `witness_good_approx_and_round` (Corollaries 1.5 & 1.6 on `Bool × Bool`, `n = 2`)
- `witness_disj_info_lb` (Theorem 6.2 on `k = 2`)
- `witness_ind_info_lb` (Theorem 6.4 on `N = 4, k = 2`)
- `witness_gap_hamming_lb` (Theorem 6.6 on `n = 4`, including `Cslib.Communication.PublicCoin.ecomplexity`)
- `witness_triangle_counting_space_lb` (Theorem 6.8 on an exact adjacency-matrix streaming algorithm with `n = 10¹⁴`, `m = 10²¹`, `τ = 10`, `ε = 1 / 1600`, `S = n²`)

## Architecture & Mathematical Details

- **Canonical carriers**: Communication complexity bounds are stated both for our interactive
  finite-round protocol model `CommProtocol` (with internal/external information cost built on
  `Cslib.Probability.PMF.condMutualInfo`) and bridged to `Cslib.Communication.PublicCoin.ecomplexity`
  via `CommProtocol.ofPublicCoin`. Streaming triangle counting uses `SimpleGraph.cliqueFinset 3`
  from Mathlib and `Cslib.Streaming.Randomized` from `CslibFrontier`.
- **Unconditional base lower bounds**: Both Theorem 6.2 (`disj_info_lb`, via BYJKS cut-and-paste,
  Hellinger–KL, and superadditivity of conditional mutual information) and Theorem 6.4
  (`ind_info_lb`, via paired-bit encoding, Fano's inequality, and Jensen's inequality) are proved
  from first principles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Explicit constants and general parameter regimes**:
  - The signed rounded-square discretization `signRoundSq` transmits both the sign bit and the
    `δ`-rounded square of conditional expectations so that conditioning on the discretized value
    incurs at most `δ` additive variance loss (`condVarMap_signRoundSq_le`).
  - Lemma 3.3 (`direct_sum_obsVar`) is proved by strong binary-split induction for every `n ≥ 1`
    (not restricted to powers of 2).
  - Theorem 6.6 (`gap_hamming_info_lb`, `gap_hamming_ecomplexity_lb`) holds for all `n ≥ 1` via
    alternating `±1` padding for `n ≥ 4 K²` and a direct 1-bit Fano argument for `1 ≤ n < 4 K²`.
  - Theorem 6.8 (`triangle_counting_space_lb`) embeds the tripartite graph directly into `Fin n`
    with stream length `≤ m` (under the simple-graph edge bound `m ≤ n²`) and covers all three
    parameter regimes (`ε² τ ≥ n`, `ε² τ < n ∧ τ ≥ n / c₂²`, and `τ < n / c₂²`) with explicit
    constants `c₁ = 10⁻²⁰`, `c₂ = 1 / 1600`, and leading space factor `1 / (4 · 10¹⁶)`.

## Module Structure

- `Papers/arxiv_2607_07396.lean` — root export module
- `Papers/arxiv_2607_07396/CondVar.lean` — conditional variance, Fact 2.1, `signRoundSq`, MAP bound
- `Papers/arxiv_2607_07396/Protocol.lean` — `CommProtocol`, information cost, variance, Proposition 2.2
- `Papers/arxiv_2607_07396/ProtocolCombinators.lean` — protocol combinators and `PublicCoin` embedding
- `Papers/arxiv_2607_07396/VarianceBound.lean` — Fact A.1, Lemma 3.2, Lemma 3.5
- `Papers/arxiv_2607_07396/DirectSum.lean` — Claims 4.1–4.3, Lemma 4.4, Lemma 3.3, Theorem 1.3, Corollary 1.5
- `Papers/arxiv_2607_07396/DirectSumRound.lean` — Claims 5.1–5.2, Lemma 5.3, Lemma 3.6, Theorem 1.4, Corollary 1.6
- `Papers/arxiv_2607_07396/IndexingLB.lean` — KL/Hellinger/Fano helpers and Theorem 6.4
- `Papers/arxiv_2607_07396/DisjointnessSetup.lean` — BYJKS distributions, cut-and-paste, coordinate bounds
- `Papers/arxiv_2607_07396/DisjointnessLB.lean` — Theorem 6.2
- `Papers/arxiv_2607_07396/GapHamming.lean` — block gadget and Theorem 6.6
- `Papers/arxiv_2607_07396/TriangleGraph.lean` — streaming model, Yao reduction, Claim 6.9, tripartite graph & exact triangle count
- `Papers/arxiv_2607_07396/TriangleCounting.lean` — Claim 6.10 and Theorem 6.8
- `Papers/arxiv_2607_07396/Witnesses.lean` — non-vacuity witnesses for all headline theorems
