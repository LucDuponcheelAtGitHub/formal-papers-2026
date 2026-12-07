# Stringology Based Cryptology (`arXiv:2604.16669`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical framework, equations, and pattern-extraction
algorithm from Victor Kebande, *"Stringology Based Cryptology"* (`arXiv:2604.16669`, `cs.CR`),
proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Stringology Based Cryptology*
- **Author(s)**: Victor Kebande
- **Copyright**: Copyright © 2026 Victor Kebande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.16669 (`arXiv:2604.16669v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The source manuscript (`main.tex`, `arXiv:2604.16669`) is a
conceptual and experimental `cs.CR` paper introducing the Stringology-Based Cryptology (SBC)
framework through Equations (1)–(8), a sliding-window extraction procedure (Algorithm 1), and empirical tables/plots (Tables 1–2, Figures 3–5), without numbered
theorem/proof environments. This package faithfully formalizes every compiled mathematical
definition, equation, and algorithm in `main.tex` on canonical Mathlib carriers (`Fin n → Bool`,
`PMF`, `Real.logb 2`) and proves the exact mathematical identities and inequalities underlying
the paper's theoretical claims across Sections II, IV, V, VI, VII, and VIII, unconditionally under
standard Lean axioms. Empirical evaluation outputs from Tables 1–2 and Figures 3–5 are experimental
data rather than mathematical theorems and are not asserted as axioms or theorems.

## Module Structure

- `Papers/arxiv_2604_16669.lean`: top-level re-export umbrella.
- `Papers/arxiv_2604_16669/Defs.lean`: core definitions for Equations (1)–(8) and Algorithm 1.
- `Papers/arxiv_2604_16669/PatternAnalysis.lean`: Algorithm 1 correctness, window-count
  conservation, probability-simplex normalization, `empiricalPatternPMF`, and exact uniform
  pattern expectation `2^{-m}` (§II.B, §VI.C).
- `Papers/arxiv_2604_16669/ThreatModel.lean`: challenge-oracle equivalence, `L¹` deviation metric
  properties, sharp total-variation and Bayes optimality theorem `Adv_A ≤ D / 2`, SBC feature
  data-processing inequality, and constructive window distinguisher (§IV–§V, §VII).
- `Papers/arxiv_2604_16669/EntropyAndPinsker.lean`: base-2 pattern Shannon entropy properties,
  maximum-entropy uniqueness (`H(p) ≤ m`, equality iff uniform), finite support entropy bound
  `H(f̂(·, S)) ≤ log₂ (n - m + 1)`, and sharp finite Pinsker inequality
  `D(p, u_m)² / (2 ln 2) ≤ m - H(p)` (§VII–§VIII, Figure 5).
- `Papers/arxiv_2604_16669/Witnesses.lean`: unconditional non-degenerate ground witnesses
  instantiating Algorithm 1 (`n = 8, m = 3`), the Figure 5 uniform baselines (`m = 8, 16, 32`),
  the single-sequence entropy bound at `n = 2^12, m = 32`, and a colliding 3-bit keystream
  generator.

## Source Correspondence

All declarations live under `namespace Papers.arxiv_2604_16669`.

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Summary |
| :--- | :--- | :--- |
| Eq. (1) (`main.tex:131–135`) | `BitSeq`, `uniformBitSeqPMF`, `keystreamDist` | Keystream generator `G(K, N) → S` and uniform distribution `U_n` over `{0, 1}^n` |
| Eq. (2) & Eq. (5) (`main.tex:143–145, 276–281`) | `substring`, `patternFreq`, `normalizedPatternFreq` | Sliding-window substring `S_{i:i+m-1}`, count `f(P, S)`, normalized frequency |
| §II.B uniform expectation (`main.tex:147`) | `card_bitSeq_substring_eq`, `uniform_window_match_prob`, `expected_patternFreq_uniform`, `expected_normalizedPatternFreq_uniform` | Exact uniform match probability `2^{-m}`, `E[f(P, S)] = (n - m + 1) * 2^{-m}`, and `E[f̂(P, S)] = 2^{-m}` |
| §IV threat model & Eq. (3) (`main.tex:204–210`) | `acceptProb`, `distinguishingAdv`, `challengeWinProb`, `challengeWinProb_sub_half_abs`, `bayesDistinguisher` | Distinguishing advantage `Adv_A`, equivalence `\|Pr[win] - 1/2\| = Adv_A / 2`, optimal Bayes distinguisher |
| §V Eq. (4) & Eq. (6) (`main.tex:260–290`) | `FeatureMap`, `sbcPatternFeatureMap`, `pmfDeviation_map_le`, `distinguishingAdv_comp_featureMap_le`, `keystream_featureMap_distinguishingAdv_le` | Feature extraction `Φ : {0, 1}^n → ℝ^d` and data-processing bounds for SBC adversaries |
| §VI.C Algorithm 1 (`\label{alg:pattern}`, `main.tex:330–346`) | `algorithm1RawCounts`, `algorithm1PatternExtraction`, `algorithm1RawCounts_eq_patternFreq`, `algorithm1PatternExtraction_eq_normalizedPatternFreq`, `sum_patternFreq_eq`, `isProbDist_algorithm1PatternExtraction`, `empiricalPatternPMF` | Executable sliding-window extraction loop, exact agreement with Eq. (2)/(5), simplex normalization |
| §VII Eq. (7) (`main.tex:384–386`) | `deviationMetric`, `pmfDeviation`, `deviationMetric_nonneg`, `deviationMetric_symm`, `deviationMetric_triangle`, `deviationMetric_eq_zero_iff`, `pmfDeviation_le_two`, `distinguishingAdv_le_half_pmfDeviation`, `distinguishingAdv_bayesDistinguisher`, `windowPatternMarginal`, `sbcWindowDistinguisher`, `distinguishingAdv_sbcWindowDistinguisher` | `L¹` deviation metric `D`, metric axioms, sharp `Adv_A ≤ D / 2`, constructive window distinguisher |
| §VII Eq. (8) & §VIII (`main.tex:479–484, 514, 557–564`) | `patternEntropy`, `patternEntropy_nonneg`, `patternEntropy_uniform`, `patternEntropy_uniform_bitSeq`, `patternEntropy_bitSeq_le`, `patternEntropy_bitSeq_eq_iff_uniform`, `patternEntropy_bitSeq_lt_of_deviation_pos`, `empiricalPatternEntropy_le_log2_windows`, `pinsker_deviation_sq_le_two_mul_klDiv`, `pinsker_deviation_sq_le_entropy_gap` | Base-2 pattern entropy `H`, maximum entropy `H(p) ≤ m`, uniqueness of `U_m`, support bound, sharp Pinsker gap |
| Ground witnesses | `witness_alg1_concrete`, `witness_fig5_uniform_entropies`, `witness_single_seq_entropy_lt_twelve`, `witness_nonuniform_keystream_sbc` | Concrete non-degenerate verifications across all pipeline stages |

## Formalization Notes

1. **Conceptual/empirical source structure**: The compiled manuscript `main.tex` (`arXiv:2604.16669`) presents the SBC framework through Equations (1)–(8), Algorithm 1, and experimental tables/figures without formal theorem/proof environments. Accordingly, this formalization defines every mathematical object in `main.tex` directly and proves the mathematical identities and inequalities corresponding to the paper's prose statements in §II.B (`main.tex:147`), §IV (`main.tex:204–212`), §V (`main.tex:258–292`), §VI.C (`main.tex:330–355`), §VII (`main.tex:384–484`), and §VIII (`main.tex:536–564`).
2. **Indexing, normalization, and entropy conventions**:
   - Substring windows `S_{i:i+m-1}` (`main.tex:144, 283, 338`) are indexed 0-based by `i : Fin (n - m + 1)` under the explicit domain guard `m ≤ n`, preventing out-of-bounds indexing and truncated-subtraction artifacts.
   - Algorithm 1 (`\label{alg:pattern}`, `main.tex:342`) specifies `"Normalize F"` without writing the denominator explicitly; we normalize by the total number of windows `n - m + 1 > 0`, which makes `algorithm1PatternExtraction hm S` a valid probability distribution on `{0, 1}^m` (`isProbDist_algorithm1PatternExtraction`).
   - Equation (8) (`main.tex:480`) uses the standard information-theoretic convention `0 * log₂ 0 = 0`, which matches Mathlib's `Real.logb 2 0 = 0`.
3. **Experimental tables and Figure 5 (`main.tex:366–522`)**: Tables 1–2 and Figures 3–5 report experimental numbers on synthetic datasets from an unspecified generic keystream generator and are not mathematical theorems. We note that the Figure 5 random-sequence baselines (`8.0, 16.0, 32.0` at `main.tex:514`) agree with the theoretical uniform-distribution entropies `H(u_m) = m` (`witness_fig5_uniform_entropies`), while for any single finite sequence of length `n = 2^12 = 4096` and `m = 32` (`main.tex:305, 315`), `witness_single_seq_entropy_lt_twelve` shows that the empirical pattern entropy is strictly bounded below `12` bits because at most `4065 < 2^12` distinct windows can occur.
