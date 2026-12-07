# Formalization of `lipics-mfcs-2026-61`

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.MFCS.2026.61`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Nearly Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity*
- **Author(s)**: Sourav Chakraborty, Anna Gal
- **Copyright**: Copyright © Sourav Chakraborty, Anna Gal (retained under CC BY 4.0).
- **Source**: `lipics-mfcs-2026-61`; DOI: https://doi.org/10.4230/LIPIcs.MFCS.2026.61; LIPIcs MFCS 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization (under standard Lean axioms) of *Nearly Tight Bounds on the Block Number of Boolean Functions in Terms of Sensitivity* (`lipics-mfcs-2026-61`), proved unconditionally without `sorry` or custom axioms, building on upstream Boolean-function, query-complexity, DNF/CNF, and randomized decision-tree libraries in `Cslib` and `CslibFrontier`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/lipics_mfcs_2026_61.lean` | Root module re-exporting all submodules. |
| `Papers/lipics_mfcs_2026_61/Defs.lean` | Definitions 1–4, 6–8, 10–12 (`minimalSensitiveBlocks`, `blockNumber`, `blockNumberLe`, `IsBrick`, `brickNumber`, `brickNumberLe`, `disjointBrickNumberAt`, `subfunction`, `IsNonConstSubfunctionBlock`, `nonConstSubfunctionDisjointAt`, `nonConstSubfunctionNumberLeAt`). |
| `Papers/lipics_mfcs_2026_61/BrickBound.lean` | Section 2: Definition 13 (`shiftedBricks`), Claim 14 (`shiftedBricks_subset`), weight/overlap counting, Theorem 9 (`brickNumberLe_le`, `brickNumber_le`), and Theorem 5 (`blockNumberLe_le`, `blockNumber_le`). |
| `Papers/lipics_mfcs_2026_61/Characterizations.lean` | Sections 3–5: Observations 15–16, parity separation (`blockNumber_parity` vs `brickNumber_parity`), Lemma 17 / Observation 18 / Claim 19 (`Nbr = Nbs` for monotone functions), and Section 5 lower bounds via threshold functions and tribes CNF. |
| `Papers/lipics_mfcs_2026_61/CoverAndTreeSize.lean` | Section 6–7: Definitions 20 and 26 (`coverNumber`, `detTreeSize`), Observation 21 (`dnfSize_eq_coverNumberFor_true`, `cnfSize_eq_coverNumberFor_false`), Theorem 22 (Ehrenfeucht–Haussler rank bound), and Equations (11)–(12). |
| `Papers/lipics_mfcs_2026_61/RandomizedSize.lean` | Section 6–7: Definition 27 (`randTreeSize`), Equation (9) (`coverNumber_le_of_randTreeSize`), relevant-coordinate reduction, Theorem 24 (`log_coverNumber_le`, `log_dnfSize_le`, `log_cnfSize_le`), and Theorem 25 (`log_detTreeSize_le`). |
| `Papers/lipics_mfcs_2026_61/Examples.lean` | Section 8: Definitions 28, 30, 31 (`andOrTreeFun`, `addressFun`, `composeFun`), Observation 29 (`sensitivity_andOrTreeFun*`), `sensitivity_addressFun`, and `sensitivity_composeFun_le`. |
| `Papers/lipics_mfcs_2026_61/ComposedBounds.lean` | Sections 8–9: Observation 32, Corollaries 33 and 34 (`corollary33_bound`, `corollary34_bound`), Section 9 non-constant sub-function lower bound (`nonConstSubfunctionNumberLeAt_addressFun_ge`), and concrete non-vacuity witnesses. |

## Paper-to-Lean Mapping

| Source Item | Lean Declaration(s) (in `Papers.lipics_mfcs_2026_61`) |
| :--- | :--- |
| Definitions 1–3 (sensitivity, block sensitivity, minimal sensitive blocks) | Upstream `Cslib.BitString.sensitivity`, `Cslib.BitString.blockSensitivity`, `Cslib.BitString.IsMinimalSensitiveBlock`; `minimalSensitiveBlocks` |
| Definition 4 (block number `Nbs`, `Nbs_ℓ`, `bs_ℓ`) | `blockNumberAt`, `blockNumber`, `blockNumberLeAt`, `blockNumberLe`, `blockSensitivityLeAt`, `blockSensitivityLe` |
| Theorem 5 (`Nbs_ℓ(f) ≤ (6 s(f))^ℓ`, `Nbs(f) ≤ (6 s(f))^{s(f)}`) | `blockNumberLe_le`, `blockNumber_le` |
| Definitions 6–8 (bricks, brick number `Nbr`, `Nbr_ℓ`, disjoint brick number) | `IsBrick`, `bricksAt`, `bricksLeAt`, `brickNumberAt`, `brickNumber`, `brickNumberLeAt`, `brickNumberLe`, `disjointBrickNumberAt`, `disjointBrickNumberLeAt` |
| Theorem 9 (`Nbr_ℓ(f) ≤ (6 s(f))^ℓ`, `Nbr(f) ≤ (6 s(f))^{s(f)}`) | `brickNumberLe_le`, `brickNumber_le` |
| Definitions 10–12 (restricted sub-function `f_{B,x}`, non-constant sub-function blocks) | `subfunction`, `IsNonConstSubfunctionBlock`, `nonConstSubfunctionDisjointAt`, `nonConstSubfunctionDisjointLeAt`, `nonConstSubfunctionNumberLeAt` |
| Definition 13 & Claim 14 (shifted bricks `S_i(B)`) | `shiftedBricks`, `shiftedBricks_subset` |
| Observations 15 & 16 (disjoint bricks & non-constant sub-functions equal `bs`) | `disjointBrickNumberAt_eq_blockSensitivityAt`, `disjointBrickNumberLeAt_eq_blockSensitivityLeAt`, `nonConstSubfunctionDisjointAt_eq_blockSensitivityAt`, `nonConstSubfunctionDisjointLeAt_eq_blockSensitivityLeAt` |
| Section 3 parity separation (`Nbs(PARITY_n) = n`, `Nbr(PARITY_n) = 2^n - 1`) | `blockNumber_parity`, `brickNumber_parity`, `brickNumberLeAt_parity` |
| Lemma 17, Observation 18, Claim 19 (`Nbr = Nbs` for monotone `f`) | `monotone_eq_of_le_of_le_of_eq`, `isBrick_subset_zero_or_one_of_monotone`, `isBrick_iff_isMinimalSensitiveBlock_of_monotone`, `brickNumber_eq_blockNumber_of_monotone`, `brickNumberLe_eq_blockNumberLe_of_monotone` |
| Section 5 lower bounds (threshold and tribes CNF) | `brickNumberLeAt_threshold_ge_of_lt`, `brickNumberLeAt_threshold_ge_of_ge`, `brickNumberLe_threshold_ge`, `tribesCNF`, `monotone_tribesCNF`, `sensitivity_tribesCNF`, `blockNumberLe_tribesCNF_ge`, `blockNumber_tribesCNF_ge` |
| Definition 20 & Observation 21 (cover number, DNF/CNF size) | `IsMonoSubcube`, `IsMonoCover`, `coverNumberFor`, `coverNumber`, `coverNumber_eq_sInf_total`, `dnfSize`, `cnfSize`, `dnfSize_eq_coverNumberFor_true`, `cnfSize_eq_coverNumberFor_false` |
| Theorem 22 (Ehrenfeucht–Haussler rank bound) | `detTreeSize_le_of_coverNumber`, `log_detTreeSize_le_of_coverNumber` |
| Equation (9) (cover number from `RSize_{1/3}` and `Nbs`) | `coverNumber_le_of_expectedLeafCount`, `coverNumber_le_of_randTreeSize` |
| Theorem 24 (`log Cov(f)`, `log DNFSize(f)`, `log CNFSize(f)`) | `log_coverNumber_le`, `log_dnfSize_le`, `log_cnfSize_le` |
| Theorem 25 (`log DSize(f)`) | `log_detTreeSize_le` |
| Equations (11)–(12) (pure-sensitivity baselines) | `detTreeSize_le_two_pow_sensitivity_pow_six`, `log_detTreeSize_le_sensitivity_pow_six`, `dnfSize_le_sensitivity_pow_five`, `log_dnfSize_le_sensitivity_pow_five` |
| Definitions 26–27 (`DSize`, `RSize`) | `detTreeSize`, `expectedLeafCount`, `randTreeSize` |
| Definition 28 & Observation 29 (AND–OR tree `T_h` and `s(T_h) = Θ(√n)`) | `andOrTreeFun`, `sensitivity_andOrTreeFun`, `sensitivity_andOrTreeFun_even`, `sensitivity_andOrTreeFun_odd` |
| Definitions 30–31 (`ADDRESS_k`, composition `f ∘ g`) | `addressFun`, `sensitivity_addressFun`, `composeFun`, `sensitivity_composeFun_le` |
| Observation 32 (`ADDRESS_k ∘ T_{2m}` sensitivity and `RSize_{1/3}`) | `sensitivity_address_comp_andOrTree_le`, `randTreeSize_le_randTreeSize_composeFun_left`, `randTreeSize_le_randTreeSize_composeFun_right`, `log_randTreeSize_address_comp_andOrTree_le` |
| Corollaries 33–34 (`N^{0.836}` bounds for `ADDRESS_k ∘ T_{2m}`) | `logb_directionalRate_lt`, `corollary_exponent_lt`, `log_detTreeSize_address_comp_andOrTree_le`, `corollary33_bound`, `log_dnfSize_address_comp_andOrTree_le`, `corollary34_bound` |
| Section 9 (`ADDRESS_k` non-constant sub-function lower bound) | `nonConstSubfunctionNumberLeAt_addressFun_ge` |

## Formalization Notes

1. **Threshold sensitivity parameter range (Section 5)**: For `TH_n^t`, the sensitivity is `max(t, n + 1 - t)` (matching `t` whenever `t ≥ (n + 1) / 2`, and `n / 2` for the balanced threshold `t = n / 2` with even `n`). Our threshold brick lower bounds (`brickNumberLeAt_threshold_ge_of_lt`, `brickNumberLeAt_threshold_ge_of_ge`, `brickNumberLe_threshold_ge`) are stated cleanly for all `1 ≤ t ≤ n`.
2. **Ehrenfeucht–Haussler display equation (Theorem 22)**: The paper's display equation for Theorem 22 omits the logarithms, writing `DSize(f) = O((Cov(f))^2 log n)`, whereas both the cited theorem (Jukna Theorem 14.32) and the paper's own derivation of Theorem 25 use the logarithmic form `log₂(DSize(f)) = O((log₂(Cov(f)))^2 log₂ n)`. We prove the full Ehrenfeucht–Haussler rank construction unconditionally in both forms: `detTreeSize_le_of_coverNumber` (`DSize(f) ≤ (n + 1) ^ (2 L (L + 1))` with `L = ⌈log₂ Cov(f)⌉`) and `log_detTreeSize_le_of_coverNumber`.
3. **Explicit constants and edge-case adjustment in Equation (9)**: The paper's Equation (9) states `Cov(f) ≤ n · (RSize_{1/3}(f))^{2 log(Nbs(f))}` with amplification constants suppressed, which also requires adjustment at small inputs (such as `n = 1` or `Nbs(f) ≤ 1`, where `log(Nbs(f)) ≤ 0`). In `coverNumber_le_of_randTreeSize` (via `coverNumber_le_of_expectedLeafCount`), we prove the unconditional explicit bound `Cov(f) ≤ (n + 1) * (12 * RSize_{1/3}(f)) ^ (70 * (Nat.clog 2 (2 * blockNumber f + 2) + 1))`, which handles all edge cases (`n = 0, 1`, constant functions, and `Nbs(f) ≤ 1`), makes all probability-amplification constants explicit, and yields the same asymptotic bounds in Theorems 24 and 25.
4. **External lower bound in Observation 32**: In Section 8, the paper quotes the lower bound `log(RSize_{1/3}(AND-OR-tree_n)) = Ω̃(n^{0.753...})` from Chattopadhyay et al. [5] alongside the upper bound from Snir [19]. Only the upper bound is used to derive Corollaries 33 and 34. We prove unconditionally the exact sensitivity of `T_h` (`Observation 29`), the general composition lower bounds `RSize_ε(f), RSize_ε(g) ≤ RSize_ε(f ∘ g)`, Snir's upper bound `log₂(RSize_{1/3}(ADDRESS_k ∘ T_{2m})) ≤ 5 (k + 1)^2 (4^m)^{log₂ α}` via `Cslib.QueryComplexity.NandTree.directional`, and both Corollaries 33 and 34 with explicit exponent `< 0.836` (`corollary_exponent_lt`).
