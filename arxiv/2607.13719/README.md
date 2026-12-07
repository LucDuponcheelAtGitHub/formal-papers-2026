# Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, coding-theoretic constructions, decoding
algorithms, stall-pattern combinatorics, error-floor union bounds, and post-processing guarantees of
Sisi Miao and Laurent Schmalen, *Low-Complexity Soft-Aided Error-and-Erasure Decoding for
Generalized Product Codes* (`arXiv:2607.13719v1`).

## Formalization Notes

The notes below record one minor diagram discrepancy encountered while formalizing Sisi Miao and
Laurent Schmalen, *Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product
Codes* (`arXiv:2607.13719v1`). All analytical theorems, equations, and proofs in the paper hold as
stated.

### 1. Figure 7-(a) Type-I Stall-Pattern Illustration on a $3 \times 4$ Grid

- **Source location**: `arXiv:2607.13719v1`, Section VI-B2 (`content.tex` lines 626–634)
  and Figure 7-(a) (`\label{fig:EaEstallPatternReverse}`, `content.tex` lines 662–728, subfigure
  (a) at lines 689–695).
- **Source description**: Section VI-B2 (lines 626–628) defines a Type-I Error-and-Erasure (EaE)
  stall pattern for component error-correcting capability $t$ as a pattern containing errors (and
  optionally erasures) whose error positions alone already form an error-only stall pattern—meaning
  every involved row and every involved column contains at least $t + 1$ errors, irrespective of
  the erasures inside the $K \times L$ grid. Line 632 notes that, by Eq. (3)
  ($|\mathcal{S}|_{\min} = \max\{K, L\} \cdot (t + 1)$), the number of erasures inside the
  $K \times L$ grid of a Type-I stall pattern is bounded above by
  $K L - \max\{K, L\} \cdot (t + 1)$. Figure 7-(a) illustrates a Type-I example for $t = 2$ on a
  $3 \times 4$ grid with 9 error crosses
  $\{(0,0), (0,1), (0,2), (1,1), (1,2), (1,3), (2,0), (2,2), (2,3)\}$ and 3 erasure marks
  $\{(0,3), (1,0), (2,1)\}$.
- **Note**: For $t = 2$, an error-only stall pattern requires at least
  $t + 1 = 3$ errors in every involved row and every involved column. On a $K \times L = 3 \times 4$
  grid, each column contains only $K = 3$ cells in total, and the paper's own upper bound from
  line 632 evaluates to $3 \cdot 4 - \max\{3, 4\} \cdot 3 = 12 - 12 = 0$ erasures. In Figure 7-(a),
  each of the 3 rows has 3 errors and 1 erasure and each of the 4 columns has 3 non-correct symbols
  in total, but columns `0`, `1`, and `3` contain only 2 errors and 1 erasure (only column `2` has
  3 errors), so the error positions alone do not form a $t = 2$ error-only stall pattern.
- **Lean counterexample and repaired $4 \times 4$ realization**
  (`Papers/arxiv_2607_13719/StallPatterns.lean`):
  - `fig7aErrors`, `fig7aErasures`, `fig7a_row_and_col_counts`, `colSlice_fig7aErrors_zero`,
    `not_isErrorOnlyStallPattern_fig7a`, and `not_isTypeIStallPattern_fig7a` verify the exact
    coordinates of Figure 7-(a) on `Fin 3 × Fin 4` and confirm that column `0` has only $2 < t + 1$
    errors, giving a counterexample to `IsErrorOnlyStallPattern 2 fig7aErrors` and
    `IsTypeIStallPattern 2 fig7aErrors fig7aErasures`.
  - `eq_empty_of_isTypeIStallPattern_three_four` proves that for $(K, L) = (3, 4)$ and $t = 2$, any
    Type-I stall pattern involving all 3 rows and all 4 columns necessarily has
    $\mathcal{S}_{\mathrm{era}} = \emptyset$ and
    $\mathcal{S}_{\mathrm{err}} = \mathrm{Fin}\,3 \times \mathrm{Fin}\,4$.
  - `card_erasures_le_of_isTypeIStallPattern` proves the general erasure upper bound
    $|\mathcal{S}_{\mathrm{era}}| \le K L - \max\{K, L\}(t + 1)$ of Section VI-B2, and
    `typeI4x4Errors`, `typeI4x4Erasures`, and `isTypeIStallPattern_typeI4x4` provide a genuine
    $4 \times 4$ Type-I stall pattern for $t = 2$ containing 12 errors (3 per row and 3 per column)
    and $4 \cdot 4 - \max\{4, 4\} \cdot 3 = 4$ erasures.

## Source & Attribution

- **Title**: *Low-Complexity Soft-Aided Error-and-Erasure Decoding for Generalized Product Codes*
- **Author(s)**: Sisi Miao, Laurent Schmalen
- **Copyright**: Copyright © 2026 Sisi Miao, Laurent Schmalen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13719 (`arXiv:2607.13719v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, constructions, algorithms, lemmas, propositions, theorems, and
corollaries are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`),
isolated inside `namespace Papers.arxiv_2607_13719` on shared canonical carriers from `Mathlib`,
`TauCeti`, and `PaperLib`:

- **Canonical coding-theoretic carriers**: binary linear codes `TauCeti.LinearCode (ZMod 2) ι`,
  minimum Hamming distance `Set.hammingMinDist`, binary cyclic codes
  `TauCeti.cyclicCodeOfGenPoly` with narrow-sense BCH consecutive-root distance and dimension bounds,
  even-weight parity extension `TauCeti.parityExtension` and `TauCeti.BinaryCode.IsEven`, and
  extended binary Hamming / eBCH codes `TauCeti.extendedBinaryHammingCode`.
- **Canonical probabilistic carriers**: centered Gaussian channel noise
  `ProbabilityTheory.gaussianReal 0 (awgnStdVar σ)`, Gaussian tail function
  `ProbabilityTheory.gaussianQ`, and Poisson event count measure
  `ProbabilityTheory.poissonMeasure`.

**Scope boundary**: Empirical Monte-Carlo waterfall and error-floor simulation plots, Optuna
hyperparameter tuning runs, and simulated numerical table entries in `arXiv:2607.13719v1`
(Tables I–III and the simulated curves in Figures 3, 4, 6, 9, and 10) are empirical evaluations
outside deductive scope. Every analytical equation, algorithm, structural identity, decoding radius,
combinatorial stall-pattern bound, parameter-free union bound, post-processing theorem,
rejection-sampling acceptance law, and zero-count Poisson confidence interval in Sections I–VII is
formalized and proved under standard Lean axioms. One minor diagram discrepancy in Figure 7-(a)
(`arXiv:2607.13719v1`, Section VI-B2) is documented with a compiling Lean counterexample and a
$4 \times 4$ Type-I realization in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.13719v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sec. I (Notation) & Sec. II-A (Channel Models, Eq. (1)) | `Papers/arxiv_2607_13719/ChannelModels.lean` | Ternary words, `erasureCount`, `nonErasedDist` & triangle inequality; scalar and matrix BPSK $\mu$ & hard decision $\psi$; `quantizeEaE`, `awgnVariance`, Eq. (1) `eaeErrorProb` & `eaeErasureProb`; exact `Measure.real` derivations on `gaussianReal` |
| Sec. II-B–D (BCH/eBCH Codes, BDD, GPCs, PCs, Staircase Codes, Figs. 1 & 2) | `Papers/arxiv_2607_13719/ProductCodes.lean` | `bchDesignedDist_le_hammingMinDist_cyclicCodeOfGenPoly`, `sub_le_finrank_cyclicCodeOfGenPoly`, `hammingMinDist_parityExtension_of_odd`; `bdd` & `isBddMiscorrection`; exact degree-2 `GeneralizedProductCode` (`card_incidentEdges_eq_two`, `two_mul_eq_mul`), `productCode C` ($[n^2, k^2, d_{\mathrm{min}}^2]$), `pcGeneralizedProductCode C`; 1-indexed `pcPhiCV`/`pcPhiCC` (Fig. 1) and `sccRate`/`sccPhiCC`/`sccPhiCV` transpose involutions (Fig. 2) |
| Sec. III (iBDD, Algs. 1 & 2) & Sec. IV (EaED, Alg. 3, Forney, Miscorrections) | `Papers/arxiv_2607_13719/ErrorErasureDecoding.lean` | Sequential GPC `gpcIbdd` & coordinate equivalence on PCs with 2D `ibddStep`/`ibddRun`; windowed iBDD & `ibddMemory`; `eaedListSize`, `complementPattern`, `fillErasures`, $2U + E \le 2t + 1$ recovery, $2U + E < d_{\mathrm{min}}$ uniqueness, $U > t$ impossibility; BDD error-increase bound, even-code parity theorem for eBCH miscorrections; `forneyEaED`, 2D Forney sweeps, and `idealEaED` |
| Sec. V (Refined DRSD, Eq. (2), Algs. 3, 4, & 5) | `Papers/arxiv_2607_13719/DynamicReliability.lean` | $q$-bit `drsClip`/`drsInc`/`drsDec`; BI-AWGN `drsIntervalProb`, channel symmetry, and IVT existence & uniqueness `existsUnique_equiprobable_drsThresholds`; `initBitDrs`, `gpcCNIsCodeword`, `gpcEffectiveBitDrs`; Eq. (2) `isDrsMiscorrectionDetected`; Alg. 3 `eaedStep` with $|\mathcal{F}| \le 2\mathcal{J}t$ bound & recovery theorem; block & windowed rDRSD (`RdrsdRegisters`, `gpcRdrsdDecode`, `windowedEffectiveCNCount`) & `rdrsdMemory` |
| Sec. VI-A & VI-B2 (Stall Patterns, Def. 1, Eq. (3), Figs. 5 & 7) | `Papers/arxiv_2607_13719/StallPatterns.lean` | `rowSlice`/`colSlice`/`involvedRows`/`involvedCols`; Def. 1 `IsErrorOnlyStallPattern`, Eq. (3) `minStallPatternSize` & exact sharpness (`isLeast_card_isErrorOnlyStallPattern`); `IsMinErrorOnlyStallPattern` & Fig. 5; BDD fixed points; Type-I/II/III stall patterns, Fig. 7-(a) analysis + $4 \times 4$ Type-I realization, Figs. 7-(b,c), and $[256, 239, 6]$ Type-III bound |
| Sec. VI-B1, VI-B2, & VI-C (Union Bounds, Eqs. (4) & (5), Fig. 6) | `Papers/arxiv_2607_13719/ErrorFloor.lean` | Exact grid enumerator $M_{K,L}^l$ (`stallPatternCountGrid`) & fiber counting bridge $\binom{n}{K}\binom{n}{L} M_{K,L}^l$; parameter-free `ibddGridUnionBound`, `eaeGridUnionBound`, `totalIbddUnionBound`, `totalEaeUnionBound`, $\mathsf{T} = 0$ reduction, and `strictAnti_eaeGridUnionBound` / `strictAnti_totalEaeUnionBound` |
| Sec. VII (Post-Processing, Theorem 1, Fig. 8, Alg. 6, Rejection Sampling, Poisson Bound) | `Papers/arxiv_2607_13719/PostProcessing.lean` | `failedRowCNs`/`failedColCNs`, `NoUndetectableComponentErrors`; Theorem 1 (`smallKL_row_recovery`, `smallKL_col_recovery`) & cardinality-bounded $|\mathcal{S}| < (t+1)d_{\mathrm{min}}$ corollary; Fig. 8 (`fig8_complement_decomposition`); Alg. 6 (`ieaedStepRestricted`, `ieaedStep`, `postProcessRound`, `postProcessTwoRounds`) with Round-1 skip & small-pattern recovery; rejection-sampling Gaussian acceptance law; `poissonMeasure` zero-count confidence bound; concrete $[8, 4, 4]$ ($t=1$) and $[16, 7, 6]$ ($t=2$) eBCH PC witnesses |
