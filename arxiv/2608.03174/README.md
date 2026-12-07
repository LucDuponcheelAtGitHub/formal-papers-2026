# Attribute-based Undetectable Watermarking for Generative AI Models (`arXiv:2608.03174v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Miryam Mi-Ying Huang, Chung-Wei Lee, Max Raffel, and Er-Cheng Tang, *"Attribute-based Undetectable Watermarking for Generative AI Models"* (`arXiv:2608.03174v1`).

Every definition (Definitions 1–14), Construction 1, Theorem 12, Lemmas 15–18, unconditional non-degenerate witnesses, and the counterexamples backing the formalization notes below are proved completely with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Attribute-based Undetectable Watermarking for Generative AI Models*
- **Author(s)**: Miryam Mi-Ying Huang, Chung-Wei Lee, Max Raffel, Er-Cheng Tang
- **Copyright**: Copyright © 2026 Miryam Mi-Ying Huang, Chung-Wei Lee, Max Raffel, Er-Cheng Tang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.03174 (`arXiv:2608.03174v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Constrained PRF Security Game (Definition 14 / `CPRFdef`, `main.tex:759–768`, `arXiv:2608.03174v1`)**:
   - The literal presentation of Definition 14 (`main.tex:759–768`) grants the adversary evaluation queries before a single `Constrain(msk, C)` query and a single challenge query `x*`, without allowing post-constrain / post-challenge evaluation queries (`Eval(msk, x)` for `x ≠ x*`). However, the hybrid reductions in Lemma 16 (`lemma:adaptive-robustness`, `main.tex:807–821`) and Lemma 17 (`lemma:undetectability`, `main.tex:878–886`) require standard Boneh–Waters (2013) adaptive CPRF security (`ConstrainedPRF.IsAdaptiveSecure`), where evaluation queries may continue interleaved with `Constrain` and `Challenge`.
   - Under standard Lean axioms, `Papers.arxiv_2608_03174.cprf_preChallenge_not_adaptive` (in `CounterexampleCPRF.lean`, built on `CounterexampleCPRFBase.lean` and `CounterexampleCPRFHit.lean`) proves that any correct, pre-challenge-secure CPRF `F₀` (`F₀.IsCorrect`, `F₀.IsPreChallengeSecure`) with `κ + 2 ≤ F₀.inLen κ`, `1 ≤ F₀.outLen κ`, and a polynomial-time valid all-false policy family `f₀` (`hf₀_pt`, `hf₀_valid`, `hf₀_false`) yields a correct CPRF `cprfCounterexample F₀` that satisfies literal pre-challenge security (`IsPreChallengeSecure`) yet fails `IsAdaptiveSecure`.
   - **Resolution**: Lemma 18 is proved directly from literal pre-challenge security (`lemma_soundness_of_preChallenge`), with `lemma_soundness` obtained immediately via `ConstrainedPRF.IsAdaptiveSecure.toPreChallengeSecure`. Lemmas 16–17 and Theorem 12 (`lemma_adaptive_robustness`, `lemma_adaptive_robustness_full`, `lemma_undetectability`, `thm_main_theorem`, `thm_main_theorem_full`) are proved under standard adaptive CPRF security (`ConstrainedPRF.IsAdaptiveSecure`).

2. **Adaptive Robustness Set `S` (Definition 9 / `def:adaptive robustness` and Lemma 16 / `lemma:adaptive-robustness`, `main.tex:546, 561–563, 805`, `arXiv:2608.03174v1`)**:
   - The informal description of adaptive robustness (`main.tex:546`) refers to perturbations of outputs generated for unauthorized attributes (`f(x) = 0`), whereas the formal game in Definition 9 (`main.tex:561–563`) inserts every generated output into `S` regardless of whether its generation attribute `x` satisfies `f(x) = 0` or `f(x) = 1`. In the proof of Lemma 16 (`main.tex:805`), the reduction relies on the perturbed output originating from an unauthorized generation (`f(x) = 0`), because an adversary holding `dk_f` can reconstruct authorized PRC keys `s_x` for `f(x) = 1`, and black-box PRC pseudorandomness/robustness plus classifier robustness do not rule out an authorized-key trapdoor that shifts an authorized output across the classifier boundary into an unauthorized attribute.
   - Under standard Lean axioms, `Papers.arxiv_2608_03174.fullAdaptiveRobustness_counterexample` (in `CounterexampleRobustness.lean`, built on `CounterexampleRobustnessBase.lean` and `CounterexampleRobustnessPRC.lean`) proves that given standard cryptographic primitives (a correct adaptively secure 1-bit CPRF `F` with a valid distinguishing policy, a PRG `G`, a `1/3`-adaptively robust pseudorandom sound PRC `P₀`, a PRF `F_prf`, and a PRG `G₁` with stretch `m ↦ if m = 0 then 1 else 16 * m`), there exists a `ConstructionComponents encBool` instantiation satisfying every hypothesis of Lemma 16 and Theorem 12 at `δ = 1/16` (`2δ = 1/8`) for which Construction 1 does not satisfy literal `ABWatermarkingScheme.IsFullAdaptiveRobust`.
   - **Resolution**: Both versions are formalized. `lemma_adaptive_robustness` and `thm_main_theorem` prove `ConstructionComponents.IsUnauthAdaptiveRobust δ` (recording unauthorized-attribute generations in `S`, matching `main.tex:546`) using only the paper's stated primitives; `lemma_adaptive_robustness_full` and `thm_main_theorem_full` prove literal `ABWatermarkingScheme.IsFullAdaptiveRobust` (`main.tex:548–566`) under the explicit sharp guard `ConstructionComponents.NoAuthorizedFlip δ`.

3. **Classifier Adversarial Robustness in Uniform PPT (Definition 3, `main.tex:438–446`)**:
   - Definition 3 (`main.tex:442–445`) defines `Classifier` as $(\delta, \varepsilon)$-adversarially robust over $\mathsf{Model}(\pi)$ for every prompt $\pi$, which in a non-uniform PPT model allows choosing a worst-case prompt $\pi$ together with adversary coins and state. In our uniform-PPT formalization (`Cslib.Probability.IsPPT` / `IsOraclePPT`), fixed-prompt robustness (`OutputClassifier.IsAdversariallyRobust`) only quantifies over deterministic polynomial-time prompt families `prompt : ℕ → List Bool`, whereas the Lemma 16 reduction (`AdaptiveRobustnessFlip.lean`) queries `Model` on prompts chosen adaptively across oracle queries depending on `dk_f` and prior responses.
   - **Resolution**: Both fixed-prompt adversarial robustness (`OutputClassifier.IsAdversariallyRobust`) and adaptive-prompt one-time-oracle adversarial robustness (`OutputClassifier.IsAdaptiveAdversariallyRobust`, together with the implication `OutputClassifier.IsAdaptiveAdversariallyRobust.toAdversariallyRobust`) are formalized in `Primitives.lean`. Lemma 16 and Theorem 12 (`lemma_adaptive_robustness`, `lemma_adaptive_robustness_full`, `thm_main_theorem`, `thm_main_theorem_full`) assume the uniform-PPT counterpart `OutputClassifier.IsAdaptiveAdversariallyRobust`.

4. **PRG Seed-Length Inversion (`StrictMono K.cprf.outLen`, Definition 5 `main.tex:464–474`, Construction 1 `main.tex:644, 660, 675`, Theorem 12 `main.tex:690–692`)**:
   - In Construction 1 (`Construction.lean`), the CPRF output `r ← CPRF.Eval(msk, x)` of length `K.cprf.outLen κ` serves as the seed to `PRG` (`Cslib.Crypto.PseudorandomGenerator`), which is indexed by its seed length `ℓ` rather than directly by the security parameter `κ`.
   - To invert `K.cprf.outLen` in polynomial time via `invertStrictMono` in the PRG reductions connecting `κ` to `Cslib.Crypto.PseudorandomGenerator` seed length (and transport negligible distinguishing advantage from `ℓ = K.cprf.outLen κ` to `κ`, which holds for all standard CPRF output-length schedules such as `κ` or `κ + 1` and fails if `outLen` is constant or non-injective), Lemmas 16–18 (`lemma_adaptive_robustness`, `lemma_adaptive_robustness_full`, `lemma_undetectability`, `lemma_soundness_of_preChallenge`, `lemma_soundness`) and Theorem 12 (`thm_main_theorem`, `thm_main_theorem_full`) include the technical hypothesis `StrictMono K.cprf.outLen`.

## Formalized Content

| Paper Item (`main.tex`) | Lean Declaration(s) (`namespace Papers.arxiv_2608_03174`) | Module |
| :--- | :--- | :--- |
| Relative Hamming distance (`main.tex:406`) | `countDiff`, `relHammingDist`, `relHammingDistSet`, `countDiff_eq_hammingDist`, `relHammingDistLtBool_eq_true_iff` | `Hamming.lean` |
| Definition 1 (`def:AI-model`, `main.tex:412–415`) | `GenerativeModel`, `GenerativeModel.sample` | `Primitives.lean` |
| Definition 2 (`def:randomness-recovery`, `main.tex:424–433`) | `RandRecovery`, `GenerativeModel.AdmitsRandRecovery` | `Primitives.lean` |
| Definition 3 (`main.tex:438–446`) | `OutputClassifier`, `OutputClassifier.IsConsistent`, `OutputClassifier.IsAdversariallyRobust`, `OutputClassifier.IsAdaptiveAdversariallyRobust` | `Primitives.lean` |
| Definitions 4 & 13 (`PRCdef`, `main.tex:452–461, 712–739`) | `SecretKeyPRC`, `SecretKeyPRC.IsAdaptiveRobust`, `SecretKeyPRC.IsSound`, `SecretKeyPRC.IsPseudorandom` | `Primitives.lean` |
| Definition 5 (`main.tex:464–474`) | `PRG` (`abbrev` of `Cslib.Crypto.PseudorandomGenerator`) | `Primitives.lean` |
| Definitions 6 & 14 (`CPRFdef`, `main.tex:479–491, 744–771`) | `ConstrainedPRF`, `ConstrainedPRF.IsCorrect`, `ConstrainedPRF.IsPreChallengeSecure`, `ConstrainedPRF.IsAdaptiveSecure` | `Primitives.lean` |
| Definition 7 (`main.tex:509–518`) | `ABWatermarkingScheme` | `Watermarking.lean` |
| Definition 8 (`def:consistency`, `main.tex:523–534`) | `ABWatermarkingScheme.IsConsistent` | `Watermarking.lean` |
| Definition 9 (`def:adaptive robustness`, `main.tex:548–566`) | `ABWatermarkingScheme.fullRobustGame`, `ABWatermarkingScheme.IsFullAdaptiveRobust`; `ConstructionComponents.IsUnauthAdaptiveRobust`, `ConstructionComponents.NoAuthorizedFlip` | `Watermarking.lean`, `Construction.lean` |
| Definition 10 (`def:abundetectability`, `main.tex:571–588`) | `ABWatermarkingScheme.envReal`, `ABWatermarkingScheme.envIdeal`, `ABWatermarkingScheme.IsUndetectable` | `Watermarking.lean` |
| Definition 11 (`def:soundness`, `main.tex:592–607`) | `ABWatermarkingScheme.soundnessGame`, `ABWatermarkingScheme.IsSound` | `Watermarking.lean` |
| Construction 1 (`construction`, `main.tex:617–686`) | `ConstructionComponents`, `abWatermarkScheme` | `Construction.lean` |
| Theorem 12 (`thm:main-theorem`, `main.tex:690–692`) | `thm_main_theorem`, `thm_main_theorem_full` | `Main.lean` |
| Lemma 15 (`lemma:consistency`, `main.tex:781–787`) | `lemma_consistency` | `Consistency.lean` |
| Lemma 16 (`lemma:adaptive-robustness`, `main.tex:790–860`) | `lemma_adaptive_robustness`, `lemma_adaptive_robustness_full` | `AdaptiveRobustness.lean` (`AdaptiveRobustness{Flip,Target,CPRFPPT,CPRF}.lean`) |
| Lemma 17 (`lemma:undetectability`, `main.tex:862–909`) | `lemma_undetectability` | `Undetectability.lean` (`CPRFHybrid.lean`, `EnvHybrids.lean`, `EnvHop3PPT.lean`, `EnvHop3.lean`) |
| Lemma 18 (`lemma:soundness`, `main.tex:912–940`) | `lemma_soundness_of_preChallenge`, `lemma_soundness` | `Soundness.lean` |
| Non-degenerate witnesses | `witnessModel`, `witnessClassifier`, `witnessPRC`, `witnessCPRF`, `witnessComponents`, `witness_admitsRandRecovery`, `witness_consistency` | `Witnesses.lean` |
| Formalization Note 1 counterexample | `cprfCounterexample`, `cprfCounterexample_isCorrect`, `cprfCounterexample_isPreChallengeSecure`, `cprfCounterexample_not_isAdaptiveSecure`, `cprf_preChallenge_not_adaptive` | `CounterexampleCPRF.lean` (`CounterexampleCPRF{Base,Hit}.lean`) |
| Formalization Note 2 counterexample | `robCxModel`, `robCxClassifier`, `robCxPRC`, `robCxComponents`, `robCxPRC_isPseudorandom`, `fullAdaptiveRobustness_counterexample` | `CounterexampleRobustness.lean` (`CounterexampleRobustness{Base,PRC}.lean`) |

## Upstream Reuse

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers and theorems:

- **Hamming distance (`Mathlib`)**: `hammingDist` (`Mathlib.InformationTheory.Hamming`).
- **Uniform strict-PPT & oracle-PPT computation (`CslibFrontier`)**: `Turing.MultiTapeTM.ComputableInPolyTime`, `encUnary`, `encBits`, `encBool`, `encList`, `encPair`, `encOption`, `bits_encList_polyTime`, `Cslib.Probability.IsPPTOn`, `IsPPT`, `IsOraclePPT`, `IsOraclePPTOn`, `IsOraclePPTOn.run_interpret_preprocess_open`, `IsOraclePPT.run_interpret_withSampleList`, `ProbOracleComp.IsQueryBounded.eval_presample`, `ProbOracleComp.runWith_simulation`, `ProbOracleComp.runWith_simulation_of_invariant`, `ProbOracleComp.runWith_map_state`.
- **Cryptographic primitives & game calculus (`CslibFrontier`)**: `Cslib.Crypto.PseudorandomGenerator` (reused directly as `PRG`), `Cslib.Crypto.PseudorandomFunction` / `PseudorandomFunctionOver`, `Cslib.Crypto.prfIdealGame_eq_lazy`, `Cslib.Crypto.ComputationallyIndistinguishable.replicate_bind`, `Cslib.Crypto.Game`, `Game.Indistinguishable`, `Game.advantage`, `Game.succProbability`, `Cslib.Crypto.Negligible`, `Cslib.BitString.uniformList`, `Cslib.RandomOracle.answer`.

## Building

```bash
lake build
```
