# Formalization of *Isaac's Condition (TU) is false* (`arXiv:2610.21899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ralf Stephan's preprint *"Isaac's Condition (TU) is false"* (`arXiv:2610.21899v1`, submitted 2026-10-15), including both refutations of Isaac's Condition `(TU)` and the Lebesgue-almost-everywhere normality remark.

## Source & Attribution

- **Title**: *Isaac's Condition (TU) is false*
- **Author(s)**: Ralf Stephan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.21899 (`arXiv:2610.21899v1`); arXiv math.NT (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All definitions, lemmas, propositions, theorems, and proofs in the formalization compile under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

- **Both proofs of the main theorem (`thm:main`)**: formalized unconditionally under standard Lean axioms (`not_conditionTU_bootstrap`, `not_conditionTUFull_bootstrap`, `not_conditionTU_pos_bootstrap`, `exists_counterexample_bootstrap` in `Bootstrap.lean`, and `not_conditionTU_fourier`, `not_conditionTUFull_fourier`, `not_conditionTU_pos_fourier`, `exists_counterexample_fourier`, `ae_mu8_counterexample` in `FourierProof.lean`).
- **Cited external theorems (`thm:ms`, `thm:del`)**: whereas the preprint's appendix recorded the Mosquera–Shmerkin and Davenport–Erdős–LeVeque theorems as cited axioms, this formalization proves **both** unconditionally under standard Lean axioms (`fourierDecay_smoothImage` in `MosqueraShmerkin.lean`; `ae_tendsto_weylAvg_zero_of_summable_div`, `ae_isEquidistributedModOne_of_summable_div`, `ae_simplyNormal_of_fourierDecay`, `ae_tendsto_freq_of_fourierDecay`, and `ae_isNormalInBase_two_of_fourierDecay` in `DavenportErdosLeVeque.lean`, backed by `PaperLib.NumberTheory.Equidistribution.FourierDecayNormality` and `PaperLib.NumberTheory.Equidistribution.MetricSpectrum`).
- **Remark 1.2 (`rem:lebesgue`)**: Borel's theorem in base `2` and the Lebesgue-almost-everywhere truth of Condition `(TU)` are formalized in `LebesgueConditionTU.lean` (`ae_isNormalInBase_two_volume`, `ae_isSimplyNormal_two_sqrt_add_dyadic_volume`, `ae_conditionTU_volume`).
- **Prose remarks not formalized as separate theorems**: Remark 4.5(i) (historical note that Kaufman's Bernoulli-convolution special case is subsumed by `thm:ms`) and Remark 4.5(ii) (Hausdorff dimension `1/3` and the Bernoulli-`p` variant via the strong law of large numbers) are prose remarks in the paper and are not formalized as standalone theorems.

## Formalization Notes

None.

## Module Map (`namespace Papers.arxiv_2610_21899`)

- `Papers/arxiv_2610_21899.lean` — root entry module re-exporting all modules of the formalization.
- `Papers/arxiv_2610_21899/Defs.lean` — core definitions: `dyadicSubring` ($\mathbb{Z}[1/2]$), binary digits `bdig`, counts `cnt`, relative frequencies `freq`, `SameTail`, `ConditionTU`, `ConditionTUFull`, `ConditionTU_pos`, `ysq`, and canonical abbreviations `fourierStieltjes`, `ssCoding`, and `ssMeasure`.
- `Papers/arxiv_2610_21899/Setting.lean` — Section 2: `Filter.limsup` bounds, bridges to `Int.fract`, `Real.digits`, `Real.digitCount`, and `Real.IsSimplyNormal 2`, and Lemmas 2.2–2.4 (`lem:shift`, `lem:carry`, `lem:zero`).
- `Papers/arxiv_2610_21899/Bootstrap.lean` — Section 3: Proposition 3.1 (`prop:local`), Lemma 3.2 (`lem:nonsquare`), Lemma 3.3 (`lem:step`), sparse dyadic construction (`bootstrapN`, `bootstrapA`, `bootstrapX`, `bootstrapXLim`, `bootstrapY`), Lemma 3.4 (`lem:x`), and the first proof of Theorem 1.1 (`thm:main`).
- `Papers/arxiv_2610_21899/SelfSimilarMeasure.lean` — Section 4 foundations: Fourier–Stieltjes transforms, homogeneous self-similar coding maps and measures, prefix-tail product decompositions, and one-step digit characteristic decay backed by `PaperLib.Dynamics.IteratedFunctionSystem.DigitCharacteristicDecay`.
- `Papers/arxiv_2610_21899/MosqueraShmerkin.lean` — Section 4, Theorem 4.1 (`thm:ms`): unconditional proof under standard Lean axioms of polynomial Fourier decay `fourierDecay_smoothImage` for strictly convex $C^2$ images of non-atomic homogeneous self-similar measures.
- `Papers/arxiv_2610_21899/DavenportErdosLeVeque.lean` — Section 4, Theorem 4.2 (`thm:del`): unconditional Davenport–Erdős–LeVeque $L^2$ Weyl equidistribution theorem and base-`2` simple and full normality from polynomial Fourier decay, backed by `PaperLib.NumberTheory.Equidistribution.FourierDecayNormality`.
- `Papers/arxiv_2610_21899/CantorEighth.lean` — Section 4, Lemma 4.4 (`lem:cantor`): Cantor $1/8$ measure `mu8` and coding `cantor8`, injectivity, non-atomicity, digit sparsity, and properties of $g(\omega) = \sqrt{\omega^2/4 + 1/4}$ (`gB`, `fourierDecay_gB_mu8`).
- `Papers/arxiv_2610_21899/FourierProof.lean` — Section 4: `mu8`-almost-everywhere counterexamples `ae_mu8_counterexample` and the second proof of Theorem 1.1 (`not_conditionTUFull_fourier`, `not_conditionTU_fourier`, `not_conditionTU_pos_fourier`, `exists_counterexample_fourier`).
- `Papers/arxiv_2610_21899/LebesgueConditionTU.lean` — Section 1, Remark 1.2 (`rem:lebesgue`): $O(|u|^{-1})$ Fourier decay on `(0, 1]`, Borel's normal number theorem in base `2`, countable dyadic translates, and `ae_conditionTU_volume`.

## Source Correspondence

| Source label | Mathematical content | Lean declarations |
| :--- | :--- | :--- |
| `thm:main` (Proof 1) | Refutation of `(TU)` via bootstrap | `not_conditionTU_bootstrap`, `not_conditionTUFull_bootstrap`, `not_conditionTU_pos_bootstrap`, `exists_counterexample_bootstrap` |
| `thm:main` (Proof 2) | Refutation of `(TU)` via Fourier decay (`mu8`-a.e.) | `ae_mu8_counterexample`, `exists_counterexample_fourier`, `not_conditionTUFull_fourier`, `not_conditionTU_fourier`, `not_conditionTU_pos_fourier` |
| `rem:lebesgue` | `(TU)` holds Lebesgue-almost everywhere | `norm_fourierStieltjes_volume_Ioc_le`, `ae_isNormalInBase_two_volume`, `ae_isSimplyNormal_two_sqrt_add_dyadic_volume`, `ae_conditionTU_volume` |
| `def:tu` | Same tail, Condition `(TU)`, and `(TU_1)` | `dyadicSubring`, `bdig`, `cnt`, `freq`, `SameTail`, `ConditionTU`, `ConditionTUFull`, `ConditionTU_pos` |
| `lem:shift` | Shifted and complemented digit-frequency limits | `abs_cnt_sub_le`, `tendsto_freq_sub`, `abs_cnt_add_sub_le`, `tendsto_freq_add` |
| `lem:carry` | Carry-stop prefix agreement and `+2^{-n}` bound | `floor_agree`, `bdig_agree`, `cnt_agree`, `cnt_add_pow` |
| `lem:zero` | Infinitely many `0` digits with non-decreasing `freq` | `exists_zero_after`, `exists_zero_freq` |
| `prop:local` | Local lower bound `f_N(y) ≥ 2/5` i.o. under `(TU_1)` | `frequently_freq_ge` |
| `lem:nonsquare` | Non-squareness of `A^2 + 4^q` and irrationality of `y(A/2^n)` | `not_isSquare_add_four_pow`, `ysq_dyadic_irrational`, `ysq_dyadic_bounds` |
| `lem:step` | Bootstrap step finding `m ≥ B` with `X_m = 0`, `f_{m-1} ≥ 2/5` | `bootstrap_step` |
| `lem:x` | `x^2` Liouville, `S_N(x)^2 ≤ N + 1`, `f_N(y(x)) ≥ 2/5` i.o. | `liouville_sq_bootstrapXLim`, `cnt_bootstrapXLim_sq_le`, `tendsto_freq_bootstrapXLim`, `frequently_freq_ysq_bootstrapXLim` |
| `thm:ms` | Mosquera–Shmerkin polynomial Fourier decay | `fourierDecay_smoothImage` |
| `thm:del` | Davenport–Erdős–LeVeque normality from Fourier decay | `ae_tendsto_weylAvg_zero_of_summable_div`, `ae_simplyNormal_of_fourierDecay`, `ae_tendsto_freq_of_fourierDecay`, `ae_isNormalInBase_two_of_fourierDecay` |
| `lem:cantor` | Injectivity, non-atomicity, and sparsity for Cantor `1/8` | `cantor8_injective`, `mu8_singleton`, `bdig_cantor8_off`, `cnt_cantor8_le` |

## Related formalizations

- **Companion Lean formalization (Ralf Stephan)** ([https://github.com/rwst/lean-code](https://github.com/rwst/lean-code)) — Original Lean formalization referenced in arXiv:2610.21899; this Lean 4 package is an independent AI-generated formalization from the paper.
