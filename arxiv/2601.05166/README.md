# Inapproximability of Counting Permutation Patterns (`arXiv:2601.05166v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Michal Opler, *"Inapproximability of Counting Permutation Patterns"* (`arXiv:2601.05166v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external or literature axioms.

## Source & Attribution

- **Title**: *Inapproximability of Counting Permutation Patterns*
- **Author(s)**: Michal Opler
- **Copyright**: Copyright © 2026 Michal Opler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.05166 (`arXiv:2601.05166v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization verifies every main theorem, auxiliary reduction, and remark in Michal Opler's preprint *"Inapproximability of Counting Permutation Patterns"* (`arXiv:2601.05166v1`), including a self-contained proof of the Marx (2010, Cor. 6.3) / Bringmann–Marx (2016) $f(k)\cdot n^{o(k / \log k)}$ ETH lower bound for balanced `Partitioned Subgraph Isomorphism` (`PSI`), built directly on `Mathlib` and `CslibFrontier` (`ETH`, `ThreeSAT`, `DecidableInSubexpTime`, `DecidableInSubexpTime.numVars_of_length`, `WHard`, `FPTReducible`, `Clique_wHard`, `PromiseProblem`, `ComputableInPolyTime`, `ComputableInO`, `ComputableInTimeO`, `ComputableInFPTTime`, and standard multi-tape Turing machine encodings `encNat`, `encRat`, `encCNF`, `encCliqueInstance`).

## Formalization Notes

- **Self-contained complexity model and `PSI` lower bounds**: Rather than assuming the $\mathsf{W}[1]$-hardness or ETH lower bound for `PSI` (Marx 2010, Cor. 6.3; Bringmann et al. 2016) as external hypotheses or using an abstract cost-accounting runtime model, this formalization works over `CslibFrontier`'s multi-tape Turing machine complexity framework (`ComputableInPolyTime`, `ComputableInTimeO`, `ComputableInFPTTime`, `DecidableInSubexpTime`, `WHard`, `ETH`) and includes self-contained proofs of both `PSI_wHard` (via `cliqueToPSI` from `Clique_wHard`) and the $f(k)\cdot n^{o(k/\log k)}$ ETH lower bound for balanced `PSI` (via Beneš routing networks, Birkhoff–von Neumann permutation-matrix decomposition, and the Sparsification Lemma).
- **Section 3 point-set coordinates (`LeftPPMReduction.lean`)**: In Section 3 of the preprint, the displayed formulas for the point pairs $B_i$ and $D^i_j$ swap the two $y$-coordinates (and the formulas for $C^i_j, D^i_j$ write offset $2k$ rather than $2n$), whereas the accompanying prose and Figure 2 specify that $B_1, \dots, B_k$ form an increasing sequence of length $2k$, $D^i_1, \dots, D^i_{n_i}$ form a co-layered permutation of increasing pairs, and all vertex-selection strips lie strictly between the anchors. The formalization implements the intended coordinates matching the prose and Figure 2 (using offset $2n$ and increasing pairs for $B_i$ and $D^i_j$) together with the rank indexing $(\alpha^i_j, \beta^i_j)$ of Equation (1).
- **Asymptotic and output-encoding conventions**: The parameterized ETH lower bounds are stated with base $(n+2)$ in $(n+2)^{o(k/\log k)}$ so that small text lengths ($n \in \{0, 1\}$) remain well-behaved without degeneracy, and Theorem 1.1 is formalized for both rational-valued (`ℚ` via `encRat`) and natural-number-valued (`ℕ` via `encNat`) approximation algorithms.

## Formalized Results

| Source item (`arXiv:2601.05166v1`) | Lean declaration (`Papers.arxiv_2601_05166.*`) | Summary |
| :--- | :--- | :--- |
| Section 2 (Preliminaries) | `FinPerm`, `PatternEmbedding`, `patternCount`, `HasLeftAlignedCopy`, `LPPM`, `GapSPPM`, `inflatePerm`, `inflateLeftmost`, `IsLayered`, `IsCoLayered`, `diagram`, `InGeneralPosition`, `existsUnique_reduction`, `cwReduction` | Permutations, copies, left-aligned copies, inflations, layered/co-layered permutations, diagrams, unique reductions, clockwise rotations |
| Section 3 (`PSI` $\mathsf{W}[1]$-hardness & ETH lower bound) | `PSI`, `PSI_wHard`, `DecidableInSubexpTime.threeSAT_of_PSI_balanced_fptSubexp`, `ETH.not_decidableInTimeO_PSI` | Self-contained `Clique → PSI` $\mathsf{W}[1]$-hardness and Beneš-network + Birkhoff–von Neumann + Sparsification proof of the balanced `PSI` ETH lower bound |
| Theorem 3.1 | `psiToLPPM`, `psiToLPPM_mem_LPPM_iff`, `computableInPolyTime_psiToLPPM`, `LPPM_wHard`, `DecidableInSubexpTime.threeSAT_of_LPPM_subexp`, `ETH.not_decidableInTimeO_LPPM` | `Left PPM` is $\mathsf{W}[1]$-hard parameterized by $k$ and has no $f(k)\cdot (n+2)^{o(k/\log k)}$-time algorithm under `ETH` |
| Theorem 3.2 (Berendsohn–Kozma–Marx 2021, Thm. 4) | `patternCount_eq_leftAlignedCount_add_deleteLeftmost`, `DecidableInSubexpTime.threeSAT_of_countPPM_subexp`, `ETH.not_computableInTimeO_countPPM` | Elementary reduction from `Left PPM` to exact `#PPM` ruling out $f(k)\cdot (n+2)^{o(k/\log k)}$-time exact counting under `ETH` |
| Theorem 4.1 (Equations (2)–(4)) | `gapReduction`, `gapReduction_yes`, `gapReduction_no`, `GapSPPM_wHard`, `GapSPPM_wHard_of_solvedBy`, `DecidableInSubexpTime.threeSAT_of_GapSPPM_subexp`, `ETH.not_solvedInTimeO_GapSPPM` | For every $0 < \varepsilon < 1/2$, $(n^{\varepsilon k}, n^{(1-\varepsilon)k})$-`GAP #PPM` is $\mathsf{W}[1]$-hard and has no $f(k)\cdot (n+2)^{o(k/\log k)}$-time solver under `ETH` |
| Theorem 1.1 | `IsMultApprox`, `IsMultApproxNat`, `DecidableInSubexpTime.threeSAT_of_approxPPM_subexp`, `ETH.not_approxPPM_subexp`, `DecidableInSubexpTime.threeSAT_of_approxPPM_nat_subexp`, `ETH.not_approxPPM_nat_subexp` | For every $0 < \varepsilon < 1/2$, computing `#π(τ)` with $n^{(1/2-\varepsilon)k}$-multiplicative error in $f(k)\cdot (n+2)^{o(k/\log k)}$ time refutes `ETH` (both `ℚ`-output via `encRat` and `ℕ`-output via `encNat`) |
| Tightness & one-sided error remarks (Sections 1 & 4) | `trivialSqrtApprox`, `trivialSqrtApprox_spec`, `IsOneSidedUpperApprox`, `IsOneSidedLowerApprox`, `ETH.not_oneSidedUpperApproxPPM_subexp`, `ETH.not_oneSidedLowerApproxPPM_subexp` | Tightness of the $n^{k/2}$ threshold from exact detection, and ETH inapproximability for one-sided $n^{(1-\varepsilon)k}$-multiplicative error ($0 < \varepsilon < 1$) |
| Non-vacuity witnesses | `witness_psi_lppm_nonvacuous`, `witness_gap_approx_nonvacuous` | Concrete non-degenerate intended-domain witnesses for `PSI`, `psiToLPPM`, `LPPM`, `GapSPPM`, and `IsMultApprox` |

## Module Structure

| Module | Role |
| :--- | :--- |
| `Papers/arxiv_2601_05166.lean` | Package umbrella re-exporting all submodules |
| `Papers/arxiv_2601_05166/PermPatterns.lean` | `FinPerm`, `PermPair`, `PatternEmbedding`, `patternCount`, `LPPM`, `GapSPPM`, `IsLittleOOverLog`, `deleteLeftmost`, `inflatePerm`, `inflateLeftmost`, `layeredPerm` |
| `Papers/arxiv_2601_05166/PermDiagrams.lean` | Point-set diagrams, general position, unique reduction, small clockwise rotation `cwReduction`, and polytime `cwReductionList` |
| `Papers/arxiv_2601_05166/BenesRouting.lean` | Recursive Beneš routing networks (`exists_benesRouting`) and encoded routing tables (`ValidRoutingTable`) |
| `Papers/arxiv_2601_05166/MatrixDecomp.lean` | Regular matrix padding and Birkhoff–von Neumann / Hall permutation-matrix decomposition in polynomial time |
| `Papers/arxiv_2601_05166/PSI.lean` | `PSIInstance`, `PSI`, polynomial-time `cliqueToPSI`, and `PSI_wHard` |
| `Papers/arxiv_2601_05166/PSIReduction.lean` | Beneš-network `3-SAT → PSI` reduction `satToPSI` and structural bounds |
| `Papers/arxiv_2601_05166/PSICorrectness.lean` | Soundness and completeness `satToPSI_mem_iff` |
| `Papers/arxiv_2601_05166/PSILowerBound.lean` | Polytime/padded complexity of `satToPSI` and self-contained balanced `PSI` ETH lower bound |
| `Papers/arxiv_2601_05166/LeftPPMReduction.lean` | Section 3 point-set reduction `psiToLPPM`, exact size bounds, and `psiToLPPM_mem_LPPM_iff` |
| `Papers/arxiv_2601_05166/LeftPPM.lean` | Polytime `psiToLPPM`, Theorem 3.1, and Theorem 3.2 |
| `Papers/arxiv_2601_05166/GapReduction.lean` | Bitmask exhaustive decider `checkLPPMOfMask`, `gapReduction`, Equation (2) (`gap_ineq_k_and_n`), and FPT time/space bound |
| `Papers/arxiv_2601_05166/GapCorrectness.lean` | Yes-instance (Equation (3)) and no-instance (Claims A & B, Equation (4)) correctness of `gapReduction` |
| `Papers/arxiv_2601_05166/Inapproximability.lean` | Theorem 4.1, Theorem 1.1, tightness and one-sided error remarks, and non-vacuity witnesses |
