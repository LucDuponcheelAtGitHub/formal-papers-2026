# Near-Optimal Covering Sequences (`arXiv:2606.29236`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Near-Optimal Covering Sequences* by Hoang Ta and Van Khu Vu, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Near-Optimal Covering Sequences*
- **Author(s)**: Hoang Ta, Van Khu Vu
- **Copyright**: Copyright © 2026 Hoang Ta, Van Khu Vu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29236 (`arXiv:2606.29236v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, example, lemma, proposition, and theorem in `main_v8.tex` (Sections 1–3, including the Main Theorem, its $\Theta_{q,R}$ corollaries, and the two-dimensional covering sequence bounds) is formalized inside `namespace Papers.arxiv_2606_29236`.
- All proofs rely exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Canonical shared carriers are reused directly from `Mathlib`, `TauCeti`, and `PaperLib`:
  - `InformationTheory.IsCoveringSequence`, `InformationTheory.cyclicTuples`, `InformationTheory.contiguousTuples`, `InformationTheory.extendedWord`, and `InformationTheory.sphere_covering_bound_real` (`PaperLib.InformationTheory.Coding.CoveringSequence`),
  - `TauCeti.hammingBall`, `TauCeti.hammingBallVolume`, and `TauCeti.coveringRadius` (`PaperLib.InformationTheory.Coding.SpherePacking`),
  - `List.IsDeBruijnSequence` and `List.exists_isDeBruijnSequence` (`PaperLib.Combinatorics.Words.DeBruijnCycle`).

## Module Map

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2606_29236.Defs` | Covering sequences, $\mathcal{L}_q(n, R)$, $K_q(n, R)$, sphere-covering lower bounds, indexed CSCs (`IsIndexedCSC`, `totalCyclicLength`, `numComponents`), Example 1.3 (`exampleCSC`), Hamming ball volume asymptotics, and Lemma 3.3 (concatenation bound). |
| `Papers.arxiv_2606_29236.RadiusOneCode` | Lemma 2.1 (`exists_deBruijn_zmod_zero_eq_one`), parameter $r_q(m)$ (`rParam`, `kParam`), LFSR coefficients (`lfsrCoeffs`), linear code $\mathcal{C}_m$ (`radiusOneCode`), parity-check matrix $H$ (`radiusOneParityCheck`), and Proposition 2.2 (`card_radiusOneCode`, `coveringRadius_radiusOneCode_le_one`). |
| `Papers.arxiv_2606_29236.RadiusOneCSC` | LFSR state update $T$ (`lfsrStep`, `lfsrPerm`), Lemma 2.3 (`bijective_lfsrStep`), state-space cycle decomposition $\mathcal{F}_m$ (`StateCycle`, `radiusOneCSC`), Proposition 2.4 (`isIndexedCSC_radiusOneCSC`, `totalCyclicLength_radiusOneCSC`), and Lemma 2.5 (`short_cycles_total_length_le`, `short_cycles_total_length_lt`, `numComponents_radiusOneCSC_le`). |
| `Papers.arxiv_2606_29236.RadiusOneAsymptotics` | Asymptotics of $r_q(m)$ (`tendsto_rParam_div`), explicit and asymptotic bounds for $Q(\mathcal{F}_m)$, $D(\mathcal{F}_m)$, and $\mathcal{L}_q(m, 1)$ (Lemma 2.6). |
| `Papers.arxiv_2606_29236.Interleaving` | Residue-class spans $m_i$ (`residueSpan`), diagonal shift $\tau$ and phase orbits (`PhaseSpace`, `diagShift`, `DiagOrbit`, `orbitRep`), interleaved family $\mathcal{P}_n$ (`interleavedCSC`), Proposition 3.1 (`isIndexedCSC_interleavedCSC`), and Proposition 3.2 (`totalCyclicLength_interleavedCSC`, `numComponents_interleavedCSC_le`, `numComponents_interleavedCSC_asymptotic`). |
| `Papers.arxiv_2606_29236.MainTheorem` | Bounds $\mathcal{L}_q(n, R) \le (2R + o_{q,R}(1)) P$ and $P \le (q^R R^R + o_{q,R}(1)) q^n / n^R$, Main Theorem (`main_theorem`) in both $q^n / n^R$ and $q^n / V_q(n, R)$ forms, and $\Theta_{q,R}$ corollaries (`coveringSequenceMinLength_isTheta_volume`, `coveringSequenceMinLength_isTheta_pow_div`). |
| `Papers.arxiv_2606_29236.TwoDim` | 2D covering sequences (`window2D`, `IsCoveringSequence2D`, `coveringSequence2DMinArea`), 2D sphere-covering lower bound (`sphere_covering_lower_bound_2d`), folding construction (`exists_isCoveringSequence2D_of_isCoveringSequence`, `coveringSequence2DMinArea_le_folding`), and constant-factor optimal 2D upper bound (`coveringSequence2DMinArea_upper_bound`). |

## Source-to-Lean Correspondence

| Source item (`main_v8.tex`) | Lean declaration(s) in `Papers.arxiv_2606_29236` |
| :--- | :--- |
| Definition 1.1 (`def:cs`, L127–129) | `InformationTheory.IsCoveringSequence` (shared), `coveringSequenceMinLength` |
| Definition 1.2 (`def:csc`, L131–141) | `IsIndexedCSC`, `totalCyclicLength`, `numComponents` |
| Example 1.3 (L144–166) | `exampleCSC`, `isIndexedCSC_exampleCSC`, `totalCyclicLength_exampleCSC`, `numComponents_exampleCSC` |
| Sphere-covering lower bounds (L169–188) | `coveringCodeMinSize_le_coveringSequenceMinLength`, `sphere_covering_lower_bound_code`, `sphere_covering_lower_bound`, `hammingBallVolume_asymptotic`, `tendsto_hammingBallVolume_div` |
| 2D covering sequence & lower bound (L244–269) | `window2D`, `IsCoveringSequence2D`, `coveringSequence2DMinArea`, `sphere_covering_lower_bound_2d` |
| Main Theorem (L281–294) & $\Theta_{q,R}$ bounds (L297–302) | `main_theorem`, `coveringSequenceMinLength_isTheta_volume`, `coveringSequenceMinLength_isTheta_pow_div` |
| 2D consequence via folding (L303–310) | `exists_isCoveringSequence2D_of_isCoveringSequence`, `coveringSequence2DMinArea_le_folding`, `coveringSequence2DMinArea_upper_bound` |
| Lemma 2.1 (`lem:debruijn`, L423–429) | `exists_deBruijn_zmod`, `exists_deBruijn_zmod_zero_eq_one` |
| Proposition 2.2 (`prop:radius-one-code`, L481–484) | `card_radiusOneCode`, `coveringRadius_radiusOneCode_le_one` |
| Lemma 2.3 (`lem:T-permutation`, L540–542) | `bijective_lfsrStep`, `lfsrPerm` |
| Proposition 2.4 (`prop:radius-one-CSC`, L640–646) | `cyclicTuples_radiusOneCSC`, `isIndexedCSC_radiusOneCSC`, `totalCyclicLength_radiusOneCSC` |
| Lemma 2.5 (`lem:short-cycles`, L674–683) | `card_fix_lfsrPerm_pow_le`, `short_cycles_total_length_le`, `short_cycles_total_length_lt`, `numComponents_radiusOneCSC_le` |
| Lemma 2.6 (`lem:radius-one-asymptotics`, L705–722) | `totalCyclicLength_radiusOneCSC_asymptotic`, `numComponents_radiusOneCSC_asymptotic`, `coveringSequenceMinLength_radius_one_asymptotic` |
| Proposition 3.1 (`prop:interleaving-cover`, L933–935) | `isIndexedCSC_interleavedCSC` |
| Proposition 3.2 (`prop:interleaving-size`, L1009–1023) | `totalCyclicLength_interleavedCSC`, `numComponents_interleavedCSC_exact`, `numComponents_interleavedCSC_le`, `numComponents_interleavedCSC_asymptotic` |
| Lemma 3.3 (`lem:concatenation`, L1078–1084) | `exists_isCoveringSequence_length_eq_of_isIndexedCSC`, `exists_isCoveringSequence_of_isIndexedCSC`, `coveringSequenceMinLength_le_of_isIndexedCSC` |

## Formalization Notes

See [Formalization Notes](#formalization-notes).

All compiled definitions, examples, lemmas, propositions, and theorems in Hoang Ta and Van Khu Vu, *Near-Optimal Covering Sequences* (`arXiv:2606.29236`, `main_v8.tex`) were verified faithfully without source discrepancies.
