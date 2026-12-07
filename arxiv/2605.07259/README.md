# Evidence-Tracked Tape Semantics for Probabilistic Computation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Liron Cohen** and **Tomer Samara**, *Evidence-Tracked Tape Semantics for Probabilistic Computation* (`arXiv:2605.07259`).

## Formalization Notes

Source: Liron Cohen and Tomer Samara, *Evidence-Tracked Tape Semantics for Probabilistic Computation*, `arXiv:2605.07259`.

None.

## Source & Attribution

- **Title**: *Evidence-Tracked Tape Semantics for Probabilistic Computation*
- **Author(s)**: Liron Cohen, Tomer Samara
- **Copyright**: Copyright © 2026 Liron Cohen, Tomer Samara (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.07259 (`arXiv:2605.07259v1`); 11th International Conference on Formal Structures for Computation and Deduction, Jul 2026, Lisbon, Portugal
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, propositions, theorems, examples, and appendix proofs of `arXiv:2605.07259` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations, zero external megatheorems, and zero open-conjecture hypotheses. Following the standing convention of the paper (Sections 3.1, 3.3, 5.1, and 6), Kleisli composition and modality measurability/almost-sure congruence for the measurable partial reader monad are indexed over countable outcome spaces `[Countable X]` equipped with the discrete $\sigma$-algebra on $X_\bot = X \uplus \{\bot\}$. All paper-specific declarations reside in `namespace Papers.arxiv_2605_07259`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| §2 (`sections/background.tex`) | `Papers/arxiv-2605.07259/Background.lean` | Complete Heyting prealgebras (`CompleteHeytingPrealgebra`, `TaggedBool`), Gödel implication on `[0, 1]` (`unitInterval_himp_eq`), discrete divergence-extended outcomes (`WithDiv`), `M`-modalities (`MModality`, `CountableMonad`, `CountableMModality`, `MModality.liftWithDiv`), monadic combinatory algebras (`IsMonadicCombinatoryAlgebra`, `IsCountableMonadicCombinatoryAlgebra`, `idComb`, `compComb`), monadic cores and evidenced frames (`MonadicCore`, `EvidencedFrame`, `MonadicCore.toEvidencedFrame`), realizability tripos fibers (`EvidencedFrame.TriposFiber`, `EvidencedFrame.TriposLe`, `EvidencedFrame.triposReindex`), and crisp indicators (`crispIndicator`). |
| §§3.1, 3.2, 3.4 (`sections/tape.tex`, `appendix.tex`) | `Papers/arxiv-2605.07259/TapeModel.lean` | Measurable partial reader monad (`TapeM`, `instCountableMonadTapeM`), tape truth values (`OmegaR`), tape modality (`tapeModality`, `tapeCountableMModality`), random-tape evidenced frame (`efTape`), measurable observables (`OmegaMeas`, `tapeModalityMeas`), expectation extraction (`expectExtract`), extraction soundness (`expectExtract_le_of_entails_efTape`) and incompleteness (`exists_expectExtract_le_not_entails_efTape`), pushforward laws (`tapeLaw`, `appLaw`), tape reindexing (`reindexTapeM`, `reindexOmega`, `reindexPred`, `reindexOmega_tapeModality`), realizable tape maps (`RealizesTapeMap`, `IsRealizableTapeMap`), uniform entailment transport (`entails_efTape_of_realizesTapeMap`), and pushforward extraction commutation (`expectExtract_reindexOmegaMeas`). |
| §3.3 (`sections/as.tex`, `appendix.tex`) | `Papers/arxiv-2605.07259/AlmostSure.lean` | Almost-sure equivalence (`aeEqOmega`), quotient frame (`OmegaAS`, `instFrameOmegaAS`), arbitrary-family essential suprema and infima (`essSupFamily`, `essInfFamily`), probability-one collapse (`probOneCollapse`), almost-sure tape modality (`asTapeModality`, `asTapeCountableMModality`), almost-sure evidenced frame (`efTapeAS`), pointwise-to-almost-sure projection (`entails_efTapeAS_of_entails_efTape`), null-singleton strictness (`nullSingletonWitness`), and quotient expectation (`expectExtractAS`). |
| §§4, 4.1, 4.2 (`sections/streams.tex`, `appendix.tex`) | `Papers/arxiv-2605.07259/Streams.lean` | Infinite bit streams (`StreamTape`), prefix cylinders (`prefixCylinder`, `measurableSpace_streamTape_eq_generateFrom_prefixCylinder`), existence and uniqueness of the fair coin product measure (`fairStreamMeasure`, `eq_fairStreamMeasure_of_prefixCylinder`), von Neumann unbiasing (`CoinVal`, `vonNeumann`, `bitFlip`, `vonNeumann_bitFlip`, `map_bitFlip_fairStreamMeasure`, `fairStreamMeasure_vonNeumann_bot`, `coe_expectExtract_vnAlphaH`, `coe_expectExtract_vnAlphaT`), binary and $k$-ary stream splitting (`tapeSplit`, `tapeSplitK`, `map_tapeSplit_fairStreamMeasure`, `map_tapeSplitK_fairStreamMeasure`, `indepFun_evenTape_oddTape`), and split sequencing (`splitBind`, `streamLaw_splitBind_apply`, `streamLaw_real_splitBind_apply`, `exists_streamLaw_bind_ne_splitBind`). |
| §4.2 Example (`sections/streams.tex`) | `Papers/arxiv-2605.07259/Amplification.lean` | Multi-tape product measure (`tapeProdMeasure`), threshold predicates (`acceptCount`, `thresholdPred`), single-tape amplification bounds (`expectExtract_thresholdPred_le_of_realizesTapeMap`), majority-of-three identity $3 p_c^2 - 2 p_c^3$ (`coe_expectExtract_thresholdPred_three_two`, `lt_majorityThree_poly`), and concrete combinatory stream-code algebra (`StreamCode`, `instIsCountableMonadicCombinatoryAlgebraStreamCode`, `isRealizableTapeMap_bitFlip_streamCode`, `isRealizableTapeMap_tapeSplit_streamCode`, `isRealizableTapeMap_tapeSplitK_streamCode`, `amplifiedTwoBit34_acceptProb`). |
| §5 (`sections/dist-must.tex`, `appendix.tex`, `sections/as.tex`) | `Papers/arxiv-2605.07259/Distributions.lean` | Concrete `StreamTape` strictness witness at $r_0 = 000\cdots$ (`mkOmegaAS_top_le_streamNullWitness`, `exists_stream_entails_efTapeAS_not_entails_efTape`), finitely supported distributions (`FinitaryDist`, `instLawfulMonadFinitaryDist`, `FinitaryDist.toPMF`), Boolean and quantitative must modalities (`mustModality`, `mustMModality`, `quantMustModality`, `quantMustMModality`), distribution evidenced frames (`efDist`, `efInternalDist`, `instIsPreorderEvidencedFrameEfDist`, `instIsPreorderEvidencedFrameEfInternalDist`, `internalLawThreshold`), pushforward output laws (`pushLaw`, `pushFinitaryDist`), almost-sure invariance vs strict coarseness (`pushLaw_eq_of_ae_eq`, `exists_streamTape_pushLaw_eq_not_ae_eq`), and `SatisfiesMust` probability-one bridges (`satisfiesMust_pushFinitaryDist_image_val_iff_probOneCollapse`, `entails_efTapeAS_crispPostMeas_iff_entails_efDist`). |
| Umbrella | `Papers/arxiv-2605.07259.lean` | Re-exports all six modules of the formalization. |
