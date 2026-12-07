# Closed Expressions for the Weight Distributions of Codes Associated with Perfect Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Tuvi Etzion, Denis Krotov, Minjia Shi, and Wenhao Song, *Closed Expressions for the Weight Distributions of Codes Associated with Perfect Codes* (`arXiv:2605.12148v1`, May 2026, `WD_PC_AR.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Closed Expressions for the Weight Distributions of Codes Associated with Perfect Codes*
- **Author(s)**: Tuvi Etzion, Denis Krotov, Minjia Shi, Wenhao Song
- **Copyright**: Copyright © 2026 Tuvi Etzion, Denis Krotov, Minjia Shi, Wenhao Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12148v1 (`arXiv:2605.12148v1`); arXiv math.CO (May 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- Every compiled definition, lemma, proposition, theorem, corollary, and proof from `WD_PC_AR.tex` (`arXiv:2605.12148v1`) is formalized in `namespace Papers.arxiv_2605_12148` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the structural uniqueness and correspondence proofs cited in the preprint to the in-preparation manuscript `[EKSS]`.
- Four literal statement discrepancies in `WD_PC_AR.tex` (Lemma 5 at `m = 3`, Theorem 8 parts 1 and 3, and Theorem 9 part 1) are formally refuted on genuine carriers via explicit counterexamples and proved in repaired form; see [Formalization Notes](#formalization-notes).
- For `r = 2` (`n = 4`, `M = 4`), every NP1CC is shown to be of Type A or Type B (`not_isTypeCNP1CC_two`), while explicit Type C realizations exist for every `3 ≤ r`.

## Canonical Carriers

All definitions and theorems operate directly on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Ambient binary words and codes: `Fin m → ZMod 2`, `Set (Fin m → ZMod 2)`, `hammingDist`, `hammingNorm` (`Mathlib`).
- Minimum distance and weight distribution: `Set.hammingMinDist`, `Set.weightDistribution` (`TauCeti.InformationTheory.Coding.Weight.Enumerator`).
- Covering radius, perfect codes, completely regular codes, and binary Hamming codes: `TauCeti.coveringRadius`, `TauCeti.IsPerfectCode`, `PaperLib.InformationTheory.Coding.IsCompletelyRegularCode`, `PaperLib.InformationTheory.Coding.IsAntipodalCode`, `TauCeti.binaryHammingCode` (`PaperLib.InformationTheory.Coding.{SpherePacking,CompletelyRegular,BinaryHamming}`).

## Module Map

- [Papers/arxiv_2605_12148/Defs.lean](Papers/arxiv_2605_12148/Defs.lean): Translates (`codeTranslate`), complements (`wordComplement`, `codeComplement`), parity extensions (`evenExtendCode`, `oddExtendCode`, `punctureLast`), extended perfect codes (`IsExtendedPerfectCode`), NP1CCs (`IsNP1CC`), partners and midwords (`AreNP1CCPartners`, `midwordSet`), Types A/B/C (`IsTypeANP1CC`, `IsTypeBNP1CC`, `IsTypeCNP1CC`), ENP1CCs (`IsENP1CC`), `simpConstNP1CC`, quotient matrices and diamond codes (`HasQuotientMatrix`, `IsDiamondCode`, `IsHypercubeFourCycle`), and the sequences `deltaVal`, `alphaVal`, `betaVal`.
- [Papers/arxiv_2605_12148/ParityAndBounds.lean](Papers/arxiv_2605_12148/ParityAndBounds.lean): Bitwise-complement and parity-extension weight identities (`weightDistribution_codeComplement`, `weightDistribution_evenExtendCode_of_even_pos`, `weightDistribution_oddExtendCode_of_odd`), sphere bounds, `lem_Pradius`, translation invariance, `thm_simpConst`, and model Hamming codes (`modelZeroedPerfectCode`, `modelNonzeroedPerfectCode`).
- [Papers/arxiv_2605_12148/PerfectAndExtendedWD.lean](Papers/arxiv_2605_12148/PerfectAndExtendedWD.lean): `1`-perfect cardinality (`natCard_eq_of_isPerfectCode_one`) and recurrence (`perfectCode_one_recurrence`), Etzion–Vardy closed formulas (`weightDistribution_perfectCode_zeroed`, `weightDistribution_perfectCode_nonzeroed`), extended perfect characterizations, and closed-form weight distributions for zeroed/even/odd extended perfect codes (`thm_wd_extended_perfect_*`).
- [Papers/arxiv_2605_12148/DiamondStructure.lean](Papers/arxiv_2605_12148/DiamondStructure.lean): Covering radius of diamond codes (`lem_SCRcover`), complete regularity equivalence (`isDiamondCode_iff_isCompletelyRegularCode`), edge-counting parameterization (`lem_paramSCR_general`, `lem_paramSCR`), `4`-cycle decomposition (`cor_CodeCycles`), parity-slice ENP1CC extraction, and weight-distribution uniqueness (`thm_WD_SR`).
- [Papers/arxiv_2605_12148/PartnerStructure.lean](Papers/arxiv_2605_12148/PartnerStructure.lean): Struik and van Wee sphere-covering bounds (`eq_struik`, `eq_vanWee`), covering-multiplicity analysis, BER25 NP1CC unique-partner theorem (`existsUnique_partner_of_isNP1CC`), ENP1CC unique-partner lemma (`existsUnique_partner_of_isENP1CC`), and Type A decomposition (`lem_TypeA`).
- [Papers/arxiv_2605_12148/TypeCRealizations.lean](Papers/arxiv_2605_12148/TypeCRealizations.lean): Explicit non-vacuous model NP1CCs of Types A and B for `2 ≤ r` (`modelTypeAZeroed`, `modelTypeANonzeroed`, `modelTypeBZeroed`, `modelTypeBNZ1`, `modelTypeBNZ2`) and coordinate-swapped Hamming Type C realizations for `3 ≤ r` (`modelTypeCZeroed1`, `modelTypeCZeroed2`, `modelTypeCNonzeroed1`, `modelTypeCNonzeroed2`).
- [Papers/arxiv_2605_12148/DiamondCorrespondence.lean](Papers/arxiv_2605_12148/DiamondCorrespondence.lean): Bidirectional correspondence between ENP1CCs and diamond codes (`propOTOENPCR`), midword-complement identity (`lem_Mid_comp`), six slice/extension characterizations (`cor_CReqENP`), and weight-distribution classification for ENP1CCs (`thm_WD_CR_E`).
- [Papers/arxiv_2605_12148/NP1CCWeightUniqueness.lean](Papers/arxiv_2605_12148/NP1CCWeightUniqueness.lean): Weight-distribution determination from `(A₀, A₁)` (`weightDistribution_eq_of_isNP1CC_of_wt0_wt1`), low-weight classification `WD1`–`WD4`, uniqueness and Type C realizability (`thm_uniqueNP1CC`), and closed-form NP1CC weight distributions (`thm_wd_npA`, `thm_wd_npB`).
- [Papers/arxiv_2605_12148/ClosedDiamondAndENP1CC.lean](Papers/arxiv_2605_12148/ClosedDiamondAndENP1CC.lean): Repaired closed-form weight distributions for all four classes of ENP1CCs (`thm_WD_ENP1CC`) and zeroed/non-zeroed diamond codes (`thm_WD_diamond`), plus palindromic symmetry (`weightDistribution_symm_of_isDiamondCode`).
- [Papers/arxiv_2605_12148/ErrataAndNonVacuity.lean](Papers/arxiv_2605_12148/ErrataAndNonVacuity.lean): Proof that no Type C NP1CC exists at `r = 2` (`not_isTypeCNP1CC_two`), the `(3, 4)` diamond code `diamondCode3` at `m = 3`, standard-axiom counterexamples for source statement discrepancies, and joint non-vacuity (`nonvacuity_r2_models`).
- [Formalization Notes](#formalization-notes): Detailed statement discrepancies, counterexample theorems, and repairs.

## Formalization Notes

All references below refer to `WD_PC_AR.tex` (`arXiv:2605.12148v1`, May 2026). Every discrepancy listed here is repairable while preserving all downstream theorems, and every counterexample and repaired statement is verified in `namespace Papers.arxiv_2605_12148` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Length Bound `m ≥ 4` (`r ≥ 2`) in Lemma 5 (`WD_PC_AR.tex:336–350`)

- **Compiled text**: Lemma 5 (`WD_PC_AR.tex:336–350`) states that if `Ĉ` is an `(m, M')` diamond code, then `m = n + 1` and `M' = 2M`, where the proof (`WD_PC_AR.tex:348–349`) concludes `r ≥ 2`, `m = 2^r + 1`, and `M' = 2^{2^r + 1 - r}` directly from `2^m = (m - 1) M'`.
- **Discrepancy**: For binary diamond codes of length `m ≥ 3`, the equation `2^m = (m - 1) M'` also admits the solution `r = 1`, `m = 3`, `M' = 4`. Concretely, `diamondCode3 := {x : Fin 3 → ZMod 2 | x 2 = 0}` is a `(3, 4)` diamond code: every codeword has `2` codeword neighbors and `1 = 3 - 2` non-codeword neighbors, and every non-codeword (`x 2 = 1`) has `1` codeword neighbor and `2 = 3 - 1` non-codeword neighbors.
- **Counterexample & repair**:
  - `Papers.arxiv_2605_12148.erratum_lem_paramSCR_fin_three` (`ErrataAndNonVacuity.lean`) proves `IsDiamondCode diamondCode3`, `Nat.card diamondCode3 = 4`, and that no `r ≥ 2` satisfies `3 = 2 ^ r + 1`.
  - `Papers.arxiv_2605_12148.lem_paramSCR_general` (`DiamondStructure.lean`) proves the sharp `1 ≤ r` parameterization unconditionally for all diamond codes, while `Papers.arxiv_2605_12148.lem_paramSCR` formalizes `2 ≤ r` under the explicit standing hypothesis `4 ≤ m`.

### 2. Weight-`n` Count `A_n(C*) = 2` vs. `1` in Theorem 8, Part 1 (`WD_PC_AR.tex:729–734`)

- **Compiled text**: Theorem 8, Part 1 (`WD_PC_AR.tex:730`) states `A_0(C*) = A_n(C*) = 1` for every zeroed `(n + 1, M)` ENP1CC (`n = 2^r`, `r ≥ 2`).
- **Discrepancy**: Evaluating the paper's own closed-form formula (`WD_PC_AR.tex:733`) at the even index `i = n = 2^r` (where `n ≡ 0 (mod 4)` for `r ≥ 2`, so `Δ_{n-1} + Δ_n = C(n/2, n/2) = 1`) yields
  `A_n(C*) = (C(n + 1, n) + (n - 1) · 1) / n = ((n + 1) + (n - 1)) / n = 2`.
  Equivalently, puncturing or restricting the corresponding zeroed diamond code gives `A_n(C*) = A_{n-1}(C) + A_n(C) = 1 + 1 = 2` for every zeroed Type A NP1CC `C` (and hence for every zeroed ENP1CC, which has a unique weight distribution by Theorem 3).
- **Counterexample & repair**:
  - `Papers.arxiv_2605_12148.erratum_thm_WD_ENP1CC_part1` (`ErrataAndNonVacuity.lean`, for every `2 ≤ r`), `erratum_thm_WD_ENP1CC_part1_r2`, and `erratum_WD_ENP1CC_part1_counterexample` (`ClosedDiamondAndENP1CC.lean`) prove `C_star.weightDistribution (2 ^ r) = 2 ≠ 1` on `evenExtendCode (modelTypeAZeroed r)`.
  - `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part1` (`ClosedDiamondAndENP1CC.lean`) proves the repaired identity `C_star.weightDistribution (2 ^ r) = 2`.

### 3. Sign in Theorem 8, Part 3 (`WD_PC_AR.tex:743–748`)

- **Compiled text**: For a non-zeroed `(n + 1, M)` ENP1CC `C*` with `A_1(C*) = 2` and odd `i > 1`, `WD_PC_AR.tex:747` prints
  `A_i(C*) = (C(n + 1, i) - (n - 1)(Δ_{i-1} + Δ_{i-2})) / n`.
- **Discrepancy**: The coefficient of `(n - 1)(Δ_{i-1} + Δ_{i-2})` is `+ (n - 1)`, not `- (n - 1)`. Because `C*` is the odd-weight slice of a zeroed diamond code (Corollary 2, bullet 4), taking complements exchanges it with the zeroed even-weight ENP1CC (`A_i(C*) = A_{n+1-i}(C*_even)`), and using `Δ_{i-1} + Δ_{i-2} = Δ_{n+1-i} + Δ_{n-i}` preserves the `+ (n - 1)` sign. At `r = 2` (`n = 4`), `C_star = oddExtendCode (modelTypeAZeroed 2)` has `A_3 = 1` and `A_5 = 1`, whereas the printed minus formula evaluates to `4` and `-1/2`.
- **Counterexample & repair**:
  - `Papers.arxiv_2605_12148.erratum_thm_WD_ENP1CC_part3_r2` (`ErrataAndNonVacuity.lean`) and `erratum_WD_ENP1CC_part3_counterexample` (`ClosedDiamondAndENP1CC.lean`) refute the `- (n - 1)` formula at `r = 2`, `i = 3, 5`.
  - `Papers.arxiv_2605_12148.thm_WD_ENP1CC_part3` (`ClosedDiamondAndENP1CC.lean`) proves the repaired `+(2 ^ r - 1)` closed formula for all `2 ≤ r` and all odd `1 < i`.

### 4. Sign and Index Guard in Theorem 9, Part 1 (`WD_PC_AR.tex:766–779`)

- **Compiled text**: For a zeroed `(n + 1, 2M)` diamond code `Ĉ` and odd `i > 1`, `WD_PC_AR.tex:776–778` states `A_i(Ĉ) = A_{n+1-i}(Ĉ)` and prints
  `A_i(Ĉ) = (C(n + 1, i) - (n - 1)(Δ_{i-1} + Δ_{i-2})) / n`.
- **Discrepancy**: Because `Ĉ` agrees at odd weights with its odd-weight slice (an ENP1CC with `A_1 = 2`), the same sign error from Theorem 8, Part 3 propagates here: the numerator term is `+(n - 1)(Δ_{i-1} + Δ_{i-2})`, not `-(n - 1)(Δ_{i-1} + Δ_{i-2})`. At `r = 2` (`n = 4`), `A_3(Ĉ) = A_5(Ĉ) = 1`, whereas the printed minus formula evaluates to `4` and `-1/2`. In addition, the symmetry `A_i(Ĉ) = A_{n+1-i}(Ĉ)` requires `i ≤ n + 1` in `ℕ` (`n + 1 - i` truncates to `0` for `i > n + 1`).
- **Counterexample & repair**:
  - `Papers.arxiv_2605_12148.erratum_thm_diamond_part1_r2` (`ErrataAndNonVacuity.lean`) and `erratum_WD_diamond_part1_counterexample` (`ClosedDiamondAndENP1CC.lean`) refute the `- (n - 1)` formula at `r = 2`, `i = 3, 5`.
  - `Papers.arxiv_2605_12148.thm_WD_diamond_part1` (`ClosedDiamondAndENP1CC.lean`) proves the repaired `+(2 ^ r - 1)` formula for all `2 ≤ r` and all odd `1 < i`, alongside `i ≤ 2 ^ r + 1 → C_hat.weightDistribution i = C_hat.weightDistribution (2 ^ r + 1 - i)`.

### 5. Additional Parameter-Regime and Typographical Notes

- **Standing `r ≥ 2` scope**: As stated in `WD_PC_AR.tex:213–215`, NP1CC parameters are `n = 2^r`, `M = 2^{2^r - r}` with `r ≥ 2`. The declarations `propOTOENPCR`, `cor_CReqENP`, `thm_WD_CR_E`, `thm_uniqueNP1CC`, `thm_WD_ENP1CC`, and `thm_WD_diamond` carry `2 ≤ r` explicitly (and `IsNP1CC r C`, and hence `IsENP1CC r C_star` in `lem_Mid_comp`, includes `2 ≤ r` in its definition).
- **Non-existence of Type C NP1CCs at `r = 2`**: For `r = 2` (`n = 4`, `M = 4`), every NP1CC is of Type A or Type B (`Papers.arxiv_2605_12148.not_isTypeCNP1CC_two` in `ErrataAndNonVacuity.lean`), whereas Type C realizations exist for all `3 ≤ r` (`modelTypeCZeroed1`, `modelTypeCZeroed2`, `modelTypeCNonzeroed1`, `modelTypeCNonzeroed2` in `TypeCRealizations.lean`). Accordingly, in Theorem 4 (`WD_PC_AR.tex:506–517`), the Type C existential realizations in `thm_uniqueNP1CC` carry `3 ≤ r` explicitly.
- **Minor typographical slips in Corollary 2 and Theorem 4**:
  - `WD_PC_AR.tex:443` omits `C* ∪` before `{c̄ : c ∈ C*}` in the inline formula of Corollary 2, bullet 1, although the prose ("by adding the complements of `C*`") specifies the union `C_star ∪ codeComplement C_star`; `cor_CReqENP_bullet1_codeComplement` formalizes the union.
  - `WD_PC_AR.tex:452` prints `(n + 1, M) diamond code Ĉ` at the beginning of Corollary 2, bullet 3 and `(n + 1, 2M) diamond` at the end of the same sentence; `cor_CReqENP_bullet3` formalizes the `(2^r + 1, 2M)` diamond code.
  - `WD_PC_AR.tex:537` (in the proof of Theorem 4) prints `C_1(C*) = 0` for `A_1(C*) = 0`.
