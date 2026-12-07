# One-Way Functions and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2026.97`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Yanyi Liu and Rafael Pass's ITCS 2026 paper on characterizing
one-way functions via the boundary worst-case hardness of randomized and deterministic time-bounded
Kolmogorov complexity, together with worst-case to errorless average-case reductions for
`MINrK^{poly}` and `MINK^{poly}`.

## Source & Attribution

- **Title**: *One-Way Functions and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity*
- **Author(s)**: Yanyi Liu and Rafael Pass
- **Copyright**: Copyright © Yanyi Liu and Rafael Pass (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2026-97`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97; LIPIcs ITCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source item | Lean declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 / Theorem 4.2 | `Papers.lipics_itcs_2026_97.theorem_1_1` / `theorem_4_2` | `Papers/lipics_itcs_2026_97/Umbrella.lean`, `OWFToBoundary.lean` |
| Theorem 1.2 / Theorem 4.1 | `Papers.lipics_itcs_2026_97.theorem_1_2` / `theorem_4_1` | `Papers/lipics_itcs_2026_97/Umbrella.lean`, `OWFToBoundary.lean` |
| Theorem 1.3 / Theorem 5.2 | `Papers.lipics_itcs_2026_97.theorem_1_3` / `theorem_5_2` | `Papers/lipics_itcs_2026_97/Umbrella.lean`, `WorstToAvg.lean` |
| Theorem 1.4 / Theorem 5.1 | `Papers.lipics_itcs_2026_97.theorem_1_4` / `theorem_5_1` | `Papers/lipics_itcs_2026_97/Umbrella.lean`, `WorstToAvg.lean` |
| Definitions 2.1–2.2 | `OneWay`, `WeakOneWayAt`, `WeakOneWay` | `Defs.lean` (re-exporting `Cslib.Crypto`) |
| Theorem 2.3 (Yao) | `Papers.lipics_itcs_2026_97.theorem_2_3` | `Defs.lean` (via `Cslib.Crypto.WeakOneWay.exists_oneWay`) |
| Definition 2.4 | `IsSparseAt`, `AdmitsLanguageCompression` | `Defs.lean` |
| Theorem 2.5 (Goldberg–Sipser) | `Papers.lipics_itcs_2026_97.theorem_2_5` | `LanguageCompression.lean` |
| Definition 2.6 | `AvgBPP`, `AvgP`, `PromiseP_subset_AvgP`, `PromiseBPP_subset_AvgBPP` | `Defs.lean` |
| Section 3 problems | `MINK`, `boundaryMINK`, `MINrK`, `boundaryMINrK`, `*PolyNotIn` | `Defs.lean` |
| Theorem 4.3 | `Papers.lipics_itcs_2026_97.theorem_4_3` | `BoundaryToOWF.lean` |
| Theorem 4.6 | `Papers.lipics_itcs_2026_97.theorem_4_6` | `BoundaryDetToOWF.lean` |
| Theorem 4.7 | `Papers.lipics_itcs_2026_97.theorem_4_7` | `OWFToBoundary.lean` |
| Theorem 4.7 (det. analogue) | `Papers.lipics_itcs_2026_97.boundaryMINKPolyNotIn_ioPromiseBPP_of_oneWay` | `OWFToBoundary.lean` |
| Non-vacuity witnesses | `exists_mem_MINrK_no`, `exists_mem_boundaryMINrK_no`, `exists_mem_boundaryMINK_no` | `Defs.lean`, `Papers/lipics_itcs_2026_97/Umbrella.lean` |

## Module Architecture

- **`Papers/lipics_itcs_2026_97/RandomizedKolmogorov.lean`**: Formalizes randomized time-bounded
  Kolmogorov complexity `randTimeBoundedAt` / `randTimeBounded` ($rK^t_\delta$) on top of
  `Cslib.Kolmogorov.universalTM`, together with monotonicity/antitonicity, counting bounds
  (`card_filter_randTimeBoundedAt_oneThird_le_lt`), simulation bounds from deterministic multi-tape
  TMs (`exists_randTimeBoundedAt_le_ofMultiTapeTM`), and the compression bridge from PPT
  decompressors (`exists_randTimeBounded_of_isPPTOn`).
- **`Papers/lipics_itcs_2026_97/Defs.lean`**: Core definitions (`OneWay`, `WeakOneWay`,
  `IsSparseAt`, `AdmitsLanguageCompression`, `AvgBPP`, `AvgP`, `ioPromiseBPP`, `MINK`,
  `boundaryMINK`, `MINrK`, `boundaryMINrK`, `E_not_subset_ioSIZE`), Yao amplification
  (`theorem_2_3`), `ioPromiseBPP_amplification`, and `not_NP_subset_AvgBPP_of_MINKPolyNotIn`.
- **`Papers/lipics_itcs_2026_97/Derandomization.lean`**: Derandomization of `PromiseBPP` and
  multi-bit PPT decompressors under `E_not_subset_ioSIZE` via
  `Cslib.Complexity.PromiseBPP_subset_PromiseP_of_isAverageCaseHard` and `Cslib.HardnessEncoding`
  (Sudan–Trevisan–Vadhan hardness encoding), yielding deterministic `K^t` bounds from randomized
  compression.
- **`Papers/lipics_itcs_2026_97/LanguageCompressionCore.lean` & `LanguageCompression.lean`**:
  Self-contained proof of Theorem 2.5 (Goldberg–Sipser language compression for `PromiseBPP`) via
  randomized binary arithmetic coding with quantized empirical prefix-density splits and Hoeffding
  concentration.
- **`Papers/lipics_itcs_2026_97/WorstToAvg.lean`**: Worst-case to errorless average-case
  reductions for `MINrK^{poly}` (Theorem 5.1, unconditional) and `MINK^{poly}` (Theorem 5.2, under
  `E_not_subset_ioSIZE`).
- **`Papers/lipics_itcs_2026_97/BoundaryToOWF.lean` & `BoundaryDetToOWF.lean`**: Construction of
  weak one-way functions from `boundary-MINrK^{poly} ∉ ioPromiseBPP` (Theorem 4.3, unconditional)
  and `boundary-MINK^{poly} ∉ ioPromiseBPP` (Theorem 4.6, under `E_not_subset_ioSIZE`).
- **`Papers/lipics_itcs_2026_97/Rate1CondEPPRGCore.lean` & `Rate1CondEPPRG.lean`**: Rate-1
  conditionally-entropy-preserving PRG construction from any one-way function supporting arbitrary
  polynomial-time seed schedules (`exists_schedule_condEPPRG`), building on
  `Pseudoentropy.matrix_fiber_correlation_le` and `LinearHash`.
- **`Papers/lipics_itcs_2026_97/Pow2PrefixPadTM.lean`**: Explicit multi-tape Turing machine
  `pow2PrefixPadTM` certifying simultaneous `K^t` and `rK_{2/3}^t` upper bounds for padded PRG
  outputs `G(z_core) ++ pad'` with linear-time tail copying (`exists_pow2PrefixPad_bounds`).
- **`Papers/lipics_itcs_2026_97/OWFToBoundary.lean`**: Shannon-entropy tail bound and distinguisher
  reduction proving Theorem 4.7, its deterministic `boundary-MINK` analogue, and the full
  equivalences of Theorems 4.1 and 4.2.
- **`Papers/lipics_itcs_2026_97/Umbrella.lean`**: Root entry point exporting Theorems 1.1–1.4
  alongside all Section 2, 4, and 5 results and non-vacuity witnesses.

## Upstream Reuse

This formalization builds directly on `CslibFrontier` and `Mathlib`, reusing:
- `Cslib.Crypto.OneWay`, `Cslib.Crypto.WeakOneWay`, `Cslib.Crypto.WeakOneWay.exists_oneWay`,
  `Pseudoentropy.matrix_fiber_correlation_le`, `LinearHash`, and
  `Cslib.Crypto.Game.advantage_eq_nndist`.
- `Cslib.Kolmogorov.universalTM`, `Cslib.Kolmogorov.timeBounded`,
  `Cslib.Kolmogorov.encard_setOf_timeBounded_lt`, and `Cslib.Kolmogorov.MINKTAt.mem_NP_polynomial`.
- `Cslib.Complexity.PromiseP`, `Cslib.Complexity.PromiseBPP`, `Cslib.Complexity.NP`,
  `Cslib.Complexity.E`, `Cslib.Complexity.PromiseBPP_subset_PromiseP_of_isAverageCaseHard`,
  `Cslib.HardnessEncoding`, and `Cslib.Complexity.repeatMajority`.
- `Cslib.Probability.PMF.entropy` and `Cslib.Probability.PMF.entropy_append_uniform`.
- `Turing.MultiTapeTM.ComputableInPolyTime` and `Cslib.Computability.IsPPTOn`.

## Formalization Notes

1. **Introduction statement of Theorem 1.4 vs. Section 5 Theorem 5.1**: In the introduction of the
   source paper, Theorem 1.4 prints `MINK^{poly} ∉ P` on the left-hand side of the equivalence
   with `MINrK^{poly} ∉ AvgP` and includes a parenthetical `(which in turn implies that NP ⊈ AvgP)`.
   Section 5 (Theorem 5.1 and its proof) states and proves `MINrK^{poly} ∉ P ↔ MINrK^{poly} ∉ AvgP`
   without that parenthetical (which is absent from Theorem 5.1 and not known unconditionally since
   `MINrK` lies in `PromiseMA` rather than `NP`). Accordingly, `theorem_1_4` and `theorem_5_1`
   formalize the Section 5 statement (`MINrKPolyNotIn (PromiseP encBits) ↔ MINrKPolyNotIn AvgP`),
   both repairing the introduction's `MINK^{poly}` typo to `MINrK^{poly}` and omitting the
   parenthetical `(which in turn implies that NP ⊈ AvgP)` clause.
2. **Threshold shift in `MINrK` / `boundary-MINrK`**: At acceptance parameter `δ = 2 / 3`, the
   source paper notes in Section 3 that `⌈log₂(1 / (1 - δ))⌉ = ⌈log₂ 3⌉ = 2`, giving YES threshold
   `n - 4` and NO threshold `n - 3` (ensuring at least `5 / 8` of `{0, 1}^n` lie in the NO set).
   `Defs.lean` formalizes both the general parameterized `MINrKAt` / `boundaryMINrKAt` and the
   canonical `δ = 2 / 3`, `shift = 2` specializations `MINrK` and `boundaryMINrK`.
3. **Theorem 4.7 proof via `pow2Seed` and `Pow2PrefixPadTM`**: To establish both `boundary-MINrK`
   and `boundary-MINK` hardness from any one-way function for all polynomials `t₁(n) ≥ 2n` without
   introducing an external `pK^t` intermediate layer, `OWFToBoundary.lean` pairs the scheduled
   rate-1 conditionally-entropy-preserving PRG (`exists_schedule_condEPPRG`) along the power-of-two
   seed schedule `s(N) = 2^(⌊log₂ N⌋ / C_pad)` with the explicit linear-tail-copying Turing machine
   `pow2PrefixPadTM`, directly certifying simultaneous `K^{t₁}` and `rK_{2/3}^{t₁}` upper bounds
   and a Shannon-entropy lower bound on the padded PRG output distribution.
