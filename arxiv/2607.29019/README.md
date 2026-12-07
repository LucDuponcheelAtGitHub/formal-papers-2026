# GoldenRetriever: Non-Interactive Homomorphic Encrypted Retrieval for Privacy-Preserving RAG

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical constructions, precision and rounding
guarantees, multiplicative-depth optimality, asymptotic computational complexity, and
cryptographic security reductions of **GoldenRetriever** (`arXiv:2607.29019`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *GoldenRetriever: Non-Interactive Homomorphic Encrypted Retrieval for Privacy-Preserving RAG*
- **Author(s)**: Yang Gao, Gang Quan, Scott Piersall, Qian Lou, Dongdong Wang, Liqiang Wang
- **Copyright**: Copyright © 2026 Yang Gao, Gang Quan, Scott Piersall, Qian Lou, Dongdong Wang, Liqiang Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29019 (`arXiv:2607.29019v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, derivations, precision bounds, complexity
analyses, and cryptographic security arguments from Sections 3, 4, 5, and the threshold-monotonicity
properties of Section 6.5 of `main.tex` (`arXiv:2607.29019`),
strictly inside `namespace Papers.arxiv_2607_29019` under standard Lean axioms. For CKKS depth
optimality (Section 4.4, `main.tex:307`), the degree-7 polarization polynomial is realized by the
factored Paterson–Stockmeyer circuit `x^4 (35 - 84x + 70x^2 - 20x^3)` (`polarizationCircuit`),
matching the optimal ciphertext–ciphertext multiplicative depth `3` proved in `Complexity.lean`.
Empirical OpenFHE timings and dataset benchmark measurements in Section 6 (Tables 1–4) are
experimental results and are outside formal theorem scope.

The formalization directly builds on canonical upstream libraries:

- **`Mathlib`**: `EuclideanSpace ℝ (Fin D)`, `Matrix`, `Polynomial`, `iteratedDeriv`, `round`,
  `Asymptotics.IsBigO` / `IsLittleO`, and `Filter`.
- **`Cslib`**: `Cslib.Computability.Circuit.Basic` (`Circuit`, `Program`, `Signature`,
  `Interpretation`, `Homomorphism`).
- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Data.Polynomial.HermiteInterpolation`
    (`Polynomial.eq_zero_of_forall_X_sub_C_pow_dvd`, `Polynomial.X_sub_C_pow_dvd_iff_taylor_coeff`),
  - `CslibFrontier.Crypto.Computational.Encryption.{Basic,Scheme}` (`PKE`, `PKE.cpaExperiment`,
    `Encryption.INDCPAOn`, `Encryption.AdversaryOf`),
  - `CslibFrontier.Crypto.Game` (`Game`, `Game.advantage`, `Game.Indistinguishable`,
    `Game.Indistinguishable.of_reduction`),
  - `CslibFrontier.Crypto.Protocols.PKE.ExplicitCoin` (`ExplicitCoinPKE`, `ExplicitCoinPKE.cpaAdvantage`),
  - `CslibFrontier.Crypto.Protocols.MPC.{Basic,Advantage}` (`MPC.Protocol`, `MPC.Schedule`,
    `MPC.PartyView`, `MPC.semiHonestAdvantage`).

## Module & Declaration Map

| Source section / equation (`main.tex`) | Lean module | Key declarations (`Papers.arxiv_2607_29019.*`) |
| :--- | :--- | :--- |
| §4.2, Eqs. (1)–(3) (`L175-194`): unit-norm cosine similarity | `Defs.lean`, `Retrieval.lean` | `cosineSimilarity`, `cosineScores`, `cosineSimilarity_eq_inner_of_unit`, `cosineSimilarity_eq_sum_of_unit`, `abs_cosineSimilarity_le_one` |
| §4.3, Eq. (4) & §6.5 (`L196-231`, `L518-536`): threshold selection & trade-off | `Defs.lean`, `Retrieval.lean` | `thresholdMask`, `selectedDocs`, `retrievalRecall`, `thresholdMask_pointwise_indep`, `selectedDocs_antitone`, `card_selectedDocs_antitone`, `retrievalRecall_antitone`, `selectedDocs_eq_of_separated` |
| §4.4, Eqs. (10)–(14) (`L260-276`): degree-7 Hermite polarization polynomial | `Defs.lean`, `Polarization.lean` | `polarizationPoly`, `polarizationPoly_boundary_zero`, `polarizationPoly_boundary_one`, `polarizationPoly_iteratedDeriv_zero`, `polarizationPoly_iteratedDeriv_one`, `no_degree_le_six_polarization`, `polarizationPoly_unique_of_natDegree_le_seven` |
| §4.4, Eqs. (15)–(17) (`L278-296`): Taylor expansion & quartic contraction | `Polarization.lean` | `polarizationPoly_fourth_deriv_zero`, `polarizationPoly_fourth_deriv_one`, `polarizationPoly_taylor_isBigO`, `polarizationPoly_error_isBigO`, `abs_eval_polarizationPoly_sub_le`, `empirical_delta_pow_four`, `polarizationPoly_error_lt_true_tolerance` |
| §4.4, Eq. (9) (`L252-256`): precision tolerance discrepancy & repair | `Polarization.lean` | `eq9_decimal_discrepancy`, `polarizationPoly_at_002_gt_typo_bound`, `polarizationPoly_error_lt_true_tolerance` |
| §4.4, Eq. (18) (`L297-306`): arbitrary flatness order & vocabulary size | `Defs.lean`, `Polarization.lean`, `Retrieval.lean` | `smoothstepPoly`, `smoothstepPoly_four_eq_polarizationPoly`, `smoothstepPoly_unique`, `smoothstepPoly_minimal_degree`, `abs_eval_smoothstepPoly_sub_le`, `exists_smoothstepPoly_for_vocab`, `goldenRetriever_exists_exact_reconstruction` |
| §4.4 (`L307`) & §5.1 (`L378`): CKKS multiplicative depth 3 optimality | `Complexity.lean` | `CkksArithOp`, `ckksSignature`, `ckksCircuitMulDepth`, `polarizationCircuit`, `polarizationCircuit_eval`, `polarizationCircuit_mulDepth`, `mulDepth_ge_three_of_computes_polarizationPoly` |
| §4.5, Eq. (19) (`L310-360`): masked token extraction & exact reconstruction | `Defs.lean`, `Retrieval.lean` | `maskedColumn`, `maskedTokenMatrix`, `reconstructTokenMatrix`, `expectedMaskedTokenMatrix`, `round_eq_of_abs_sub_lt_half`, `abs_masked_token_sub_lt_half`, `goldenRetriever_exact_reconstruction`, `goldenRetriever_exact_reconstruction_60000`, `goldenRetriever_nonvacuity_witness` |
| §5.1 (`L361-393`): stage-by-stage & overall `O(B(D + T))` vs. `Θ(B^2)` | `Defs.lean`, `Complexity.lean` | `GoldenRetrieverCost`, `totalOps`, `pairwiseRankingOps`, `totalOps_le`, `totalOps_isBigO_B_mul_D_add_T`, `totalOps_isBigO_corpus_size`, `totalOps_isLittleO_pairwiseRankingOps`, `totalOps_lt_pairwiseRankingOps` |
| §3 & §5.2 (`L122-137`, `L394-416`): IND-CPA & semi-honest 3-party security | `Security.lean` | `concreteServerView_advantage_eq_cpa`, `fullStructure_trace_advantage_eq_cpa`, `indcpa_implies_serverView_indistinguishable`, `goldenRetrieverProtocol`, `goldenRetrieverProtocol_semiHonestAdvantage_eq_cpaAdvantage`, `variableLength_access_pattern_leakage`, `security_protocol_nonvacuity_witness` |

## Formalization Notes

1. **Decimal evaluation of `0.5 / V` in Eq. (9) (`main.tex:252-256`, `arXiv:2607.29019`)**:
   For the conservative vocabulary bound `V = 60,000`, Section 4.4 writes
   `|m - 1| < 0.5 / V = 8.33 × 10^{-7}`. The exact quotient is
   `0.5 / 60,000 = 1 / 120,000 ≈ 8.333 × 10^{-6}`, which is ten times larger than the printed
   decimal value (`Papers.arxiv_2607_29019.eq9_decimal_discrepancy`). Under the printed
   decimal value `8.33 × 10^{-7}`, the degree-7 polarization polynomial at `ε = 0.02` exceeds the
   bound since `f(0.02) ≈ 5.34 × 10^{-6} > 8.33 × 10^{-7}`
   (`Papers.arxiv_2607_29019.polarizationPoly_at_002_gt_typo_bound`). Under the exact
   requirement `0.5 / 60,000 = 1 / 120,000`, however,
   `|f(b + ε) - b| ≤ 5.8733056 × 10^{-6} < 0.5 / 60,000` holds strictly for every `b ∈ {0, 1}`
   and every `|ε| ≤ 0.02` (`Papers.arxiv_2607_29019.polarizationPoly_error_lt_true_tolerance`),
   yielding exact integer recovery of all tokens in `[0, 60,000)` with no extra constant-factor
   caveat (`Papers.arxiv_2607_29019.goldenRetriever_exact_reconstruction_60000`, jointly
   witnessed on a non-degenerate unit-norm corpus by
   `Papers.arxiv_2607_29019.goldenRetriever_nonvacuity_witness`).
