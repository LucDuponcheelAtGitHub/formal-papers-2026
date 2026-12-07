# Neural Stringology Based Cryptanalysis of EChaCha20 (`arXiv:2604.13289`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equations, and Lemma 1 of Victor Kebande,
*"Neural Stringology Based Cryptanalysis of EChaCha20"* (`arXiv:2604.13289`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Neural Stringology Based Cryptanalysis of EChaCha20*
- **Author(s)**: Victor Kebande
- **Copyright**: Copyright © 2026 Victor Kebande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13289 (`arXiv:2604.13289`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, equations, and the deductive claim (Lemma 1)
in `main.tex` (`arXiv:2604.13289v1`) inside `namespace Papers.arxiv_2604_13289`, building
on canonical carriers from `Mathlib`, `Cslib`, and `CslibFrontier` (`Cslib.BitString`,
`Cslib.Crypto.PRG.Generator`, `Cslib.Crypto.PRG.Family`, `Cslib.Crypto.Game`,
`Cslib.Crypto.Negligible`, `Cslib.Probability.PMF`, `Cslib.Probability.StatisticalDistance`, and
`Cslib.Algorithms.Lean.KMP.kmpMatchesList`).

The empirical machine-learning experiments, trained model metrics, tables, and plots reported in
Sections VII–VIII (`main.tex:377-684`) are experimental evaluations rather than deductive claims;
the underlying confusion-matrix evaluation formulas (`main.tex:454-463, 504-549`) and their exact
balanced accuracy–ROC separation identity are formalized in `Metrics.lean`.

## Modules

- [Papers/arxiv_2604_13289.lean](Papers/arxiv_2604_13289/): umbrella module re-exporting all
  submodules.
- [Papers/arxiv_2604_13289/EChaCha20.lean](Papers/arxiv_2604_13289/EChaCha20.lean): six-word 32-bit EChaCha20 extended
  quarter-round transformation (`SixWordBlock`, `extendedQuarterRound`, `extendedQuarterRoundInv`),
  its bijectivity and uniformity preservation under `r`-round iteration, and the keystream generator
  specialization (`KeystreamGenerator`, `EChaCha20Generator`) with expanding-length obstruction.
- [Papers/arxiv_2604_13289/Stringology.lean](Papers/arxiv_2604_13289/Stringology.lean): substring extraction
  (`substringAt`), pattern occurrence count `f(P, S)` (`patternFreq`), exact correspondence with
  Knuth–Morris–Pratt search (`patternFreq_eq_kmpMatchesList_length`), normalized `m`-gram feature
  extraction (`mGramFeatureMap`), exact `2 ^ (-m)` uniform observation probability and expected
  frequency (`prob_substringAt_eq_uniform`, `expected_patternFreq_uniform`,
  `expected_normalizedPatternFreq_uniform`), and the random-window pattern distinguisher
  (`windowMatchAdversary`).
- [Papers/arxiv_2604_13289/Distinguisher.lean](Papers/arxiv_2604_13289/Distinguisher.lean): Neural Stringology
  Cryptanalysis (NSC) distinguisher (`FeatureMap`, `NeuralClassifier`, `inducedAdversary`),
  balanced classification accuracy (`classificationGame`, `classificationAccuracy`), exact
  advantage–accuracy identity (`advantage_eq_two_mul_abs_classificationAccuracy_sub_half`),
  concrete/exact/asymptotic versions of Lemma 1 and Equation 8, data-processing and Bayes-optimal
  statistical-distance bounds, formalization-note counterexamples, and unconditional non-degenerate
  joint-hypothesis witnesses.
- [Papers/arxiv_2604_13289/Metrics.lean](Papers/arxiv_2604_13289/Metrics.lean): confusion-matrix evaluation metrics
  (`ConfusionMatrix`, `accuracy`, `precision`, `tpr`, `fpr`, `f1Score`), harmonic-mean identity for
  `F₁`, finite-sample bridge (`ofSamples`), and the empirical balanced accuracy–ROC separation
  identity (`abs_tpr_sub_fpr_eq_two_mul_abs_accuracy_sub_half`).

## Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2604_13289.*`) |
| :--- | :--- |
| §II.B Extended `QR-Fs` (`main.tex:126-141`) | `SixWordBlock`, `extendedQuarterRound`, `extendedQuarterRoundInv`, `extendedQuarterRound_bijective`, `uniform_map_extendedQuarterRound_iter` |
| §IV Eq. 1, §V Eq. 4, §VI.A Keystream generator `𝒢(K, N) → S` (`main.tex:228-233, 275-280, 307-311, 398-410`) | `KeystreamGenerator`, `EChaCha20Generator`, `keystream_outputDist_eq_independent`, `echacha20_isExpanding`, `echacha20_not_secure_zero` |
| §IV–VI.D Distinguishing advantage `Adv_𝒜` (`main.tex:256-262, 288-295, 362-365`) | `Cslib.Crypto.PRG.Generator.advantage` applied to `inducedAdversary` |
| §VI.B Eq. 5 Pattern frequency `f(P, S)` & KMP (`main.tex:77, 153, 218, 328, 427`) | `substringAt`, `patternMatches`, `patternFreq`, `patternFreq_eq_kmpMatchesList_length`, `sum_patternFreq_eq` |
| §IV, §VI.B, §VII.C Expected uniform pattern probability `2 ^ (-m)` (`main.tex:250, 333, 430`) | `uniform_map_substringAt`, `prob_substringAt_eq_uniform`, `expected_patternFreq_uniform`, `expected_normalizedPatternFreq_uniform`, `abs_expected_normalizedPatternFreq_sub_le_dist`, `advantage_windowMatchAdversary` |
| §VI.A, §VI.C Eq. 6 Feature extraction `Φ : {0,1}^n → ℝ^d` (`main.tex:318, 335, 342, 388`) | `FeatureMap`, `normalizedPatternFreq`, `mGramFeatureMap`, `sum_mGramFeatureMap_eq_one` |
| §VI.D Neural classifier `ℳ : ℝ^d → {0,1}` (`main.tex:355, 439`) | `NeuralClassifier`, `inducedAdversary` |
| §VI.D Lemma 1 & Proof Sketch (`main.tex:369-374`) | `classificationAccuracy_eq`, `advantage_eq_two_mul_abs_classificationAccuracy_sub_half`, `lemma_1_distinguisher_of_accuracy_gt`, `lemma_1_distinguisher_of_accuracy_gt_eps`, `lemma_1_nsc_echacha20`, `lemma_1_asymptotic_non_negligible`, `advantage_le_dist_feature`, `classificationAccuracy_eq_half_of_uniform`, `exists_optimal_classifier_of_injective`, `nsc_mgram_nonvacuity_witness`, `echacha20_nsc_mgram_nonvacuity_witness` |
| §VIII.A Eq. 8 Accuracy–distinguisher relation (`main.tex:480-484`) | `lemma_1_distinguisher_of_accuracy_eq` |
| §VII.F & Fig. 2 Classification metrics (`main.tex:454-463, 504-549`) | `ConfusionMatrix`, `ConfusionMatrix.accuracy`, `ConfusionMatrix.precision`, `ConfusionMatrix.tpr`, `ConfusionMatrix.fpr`, `ConfusionMatrix.f1Score`, `ConfusionMatrix.f1Score_eq_harmonic_mean`, `ConfusionMatrix.accuracy_eq_of_balanced`, `ConfusionMatrix.abs_tpr_sub_fpr_eq_two_mul_abs_accuracy_sub_half`, `ConfusionMatrix.ofSamples` |

## Formalization Notes

1. **Factor-of-2 constant in the Proof Sketch of Lemma 1 (`main.tex:373`, `arXiv:2604.13289`).**
   The proof sketch of Lemma 1 states that if `ℳ` correctly classifies sequences with probability
   greater than `1/2 + ε`, then the induced adversary `𝒜` has advantage `ε`. Under the paper's
   definition of distinguishing advantage
   `Adv_𝒜 = |Pr[𝒜(S) = 1 | S ← 𝒢(K, N)] - Pr[𝒜(S) = 1 | S ← U_n]|`
   (`main.tex:256-262, 288-295, 362-365`) and balanced real/random sampling (`main.tex:400, 470`),
   exact balanced accuracy satisfies
   `Adv_𝒜 = 2 * |Pr[ℳ(Φ(S)) = y] - 1/2|`
   (`Papers.arxiv_2604_13289.advantage_eq_two_mul_abs_classificationAccuracy_sub_half`). Thus
   accuracy `1/2 + ε` (`ε ≥ 0`) yields exact advantage `2 * ε` rather than `ε`
   (`Papers.arxiv_2604_13289.lemma_1_distinguisher_of_accuracy_eq`). A concrete non-constant
   witness at `ε = 1/4` with accuracy `3/4` and exact advantage `1/2 ≠ 1/4` is proved in
   `Papers.arxiv_2604_13289.lemma_1_factor_two_witness`. Because `2 * ε ≥ ε` for `ε ≥ 0`, the
   statement of Lemma 1 (`main.tex:369-371`) holds in full and with the sharper bound
   `Adv_𝒜 > 2 * ε` (`Papers.arxiv_2604_13289.lemma_1_distinguisher_of_accuracy_gt` and
   `Papers.arxiv_2604_13289.lemma_1_distinguisher_of_accuracy_gt_eps`).

2. **Implicit balanced-prior hypothesis in Lemma 1 (`main.tex:369-371`, `arXiv:2604.13289`).**
   While the experimental protocol (`main.tex:400, 470`) explicitly draws equal numbers of
   cipher-generated and uniformly random sequences, the statement of Lemma 1 does not repeat the
   balanced `1/2` class-prior condition. Under an unbalanced class prior `p ≠ 1/2`, classification
   accuracy strictly above `1/2` does not imply a nonzero distinguishing advantage:
   `Papers.arxiv_2604_13289.unbalanced_prior_accuracy_without_advantage` proves that at prior
   `p = 3/4` on a perfectly uniform keystream generator (`Adv_𝒜 = 0`), a constant classifier
   achieves `weightedClassificationAccuracy = 3/4 > 1/2`.

3. **Notation conventions (`main.tex:131-141, 239-247`, `arXiv:2604.13289`).**
   In Section II.B (`main.tex:131-136`), the extended quarter-round formulas typeset `\ll` while
   the immediately following legend (`main.tex:140-141`) specifies left rotation by `r` bits
   (`\lll r`). `extendedQuarterRound` follows the legend using `BitVec.rotateLeft`;
   `extendedQuarterRoundGen_bijective` proves bijectivity uniformly for arbitrary mixing maps
   (covering both left rotation and logical left shift), and
   `extendedQuarterRound_non_identity_witness` shows on a concrete 32-bit block that the two
   operations are distinct. Separately, Equation 2 (`main.tex:239-247`) repeats the distinguishing
   advantage expression where the surrounding sentence introduces pattern counts; the pattern
   occurrence frequency formula appears as Equation 5 (`main.tex:328`) and is formalized by
   `patternFreq`.
