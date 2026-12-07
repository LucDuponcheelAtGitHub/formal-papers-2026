# Formalization of *Three Improved Lower Bounds for Binary Error-Correcting Codes* (`arXiv:2610.11609v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies or formalization notes were found in the compiled source (`code_arxiv.tex`, version `arXiv:2610.11609v1`) during formalization:

- All definitions, parameters, and explicit decimal codewords in Section 4 (`code_22_84_9`, `code_24_196_9`, `code_25_65_11`) agree with the ancillary codeword files (`anc/code_{22_84_9,24_196_9,25_65_11}.txt`) and pass exhaustive kernel verification in Lean 4 (`Papers/arxiv_2610_11609/Codes.lean`).
- Proposition 3.1 ($A_2(22, 9) \ge 84$, $A_2(24, 9) \ge 196$, $A_2(25, 11) \ge 65$), the odd-distance parity-extension/puncturing identity $A_2(n, d) = A_2(n + 1, d + 1)$ yielding $A_2(23, 10) \ge 84$, $A_2(25, 10) \ge 196$, and $A_2(26, 12) \ge 65$, and the multi-block concatenation lower bounds $A_2(n k, d) \ge A_2(n, d)^k$ hold unconditionally as stated.

## Source & Attribution

- **Title**: *Three Improved Lower Bounds for Binary Error-Correcting Codes*
- **Author(s)**: Kazuki Ota, Takayuki Osa, Tatsuya Harada
- **Copyright**: Copyright © 2026 Kazuki Ota, Takayuki Osa, Tatsuya Harada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11609 (`arXiv:2610.11609v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This Lean 4 formalization (`Papers.arxiv_2610_11609`) proves all mathematical definitions, propositions, examples, explicit codeword verifications, and corollaries of the compiled source (`code_arxiv.tex`, version `arXiv:2610.11609v1`) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero non-standard axioms:

- **Binary $(n, M, d)$ codes and nearest-neighbor error correction** (`Papers/arxiv_2610_11609/Basic.lean`):
  - `IsBinaryCode` formalizes binary $(n, M, d)$ codes as subsets $S \subseteq \{0, 1\}^n$ (`Finset (Fin n → Fin 2)`) of cardinality $M$ with pairwise `hammingDist` at least $d$, linked to the extremal packing size $A_2(n, d) = \mathrm{TauCeti.maxHammingCodeCard}\ 2\ n\ d$ (`IsBinaryCode.card_le_maxHammingCodeCard`, `maxHammingCodeCard_two_eq_sup`).
  - `hammingDist_lt_of_isBinaryCode` and `nearest_neighbor_corrects_floor_half` formalize unique nearest-neighbor decoding for any error pattern of weight at most $\lfloor(d - 1) / 2\rfloor$.
  - `exampleCode5_4_3`, `isBinaryCode_exampleCode5_4_3`, `exampleCode5_4_3_pairwise_dists`, `exampleCode5_4_3_corrects_single_bit_error`, and `exampleCode5_4_3_misdecodes_two_bit_error` verify the illustrative $(5, 4, 3)$ code $S = \{00000, 00111, 11001, 11110\}$ from Figure 1.
  - `maxHammingCodeCard_two_odd_eq_succ` proves the odd-distance parity-extension and puncturing identity $A_2(n, d) = A_2(n + 1, d + 1)$ for odd $d$, and `pow_maxHammingCodeCard_two_le_mul` proves the multi-block concatenation inequality $A_2(n, d)^k \le A_2(n k, d)$.
- **MSB-first word encoding and kernel-verified exhaustive verifier** (`Papers/arxiv_2610_11609/Verifier.lean`):
  - `wordToBits` and `bitsToWord` formalize the big-endian integer representation of $n$-bit words (`wordToBits_bitsToWord`, `bitsToWord_wordToBits`), and `hammingDist_wordToBits` identifies Hamming distance on `{0, 1}^n` with `Nat.bitHammingDist`.
  - `fastPopcount28` and `verifyWordList` provide a kernel-computable exhaustive pairwise verifier whose soundness (`verifyWordList_sound`, `verifyWordList_of_pairwise`) yields `IsBinaryCode n M d` and $M \le A_2(n, d)$.
- **Explicit binary codes** (`Papers/arxiv_2610_11609/Codes.lean`):
  - `codeWords22_84_9`, `codeWords24_196_9`, and `codeWords25_65_11` record the three explicit codeword lists from Section 4, verified in the Lean kernel to form valid $(22, 84, 9)$, $(24, 196, 9)$, and $(25, 65, 11)$ binary codes: `isBinaryCode_explicitCode22_84_9` via `verifyWordList_codeWords22_84_9`, `isBinaryCode_explicitCode24_196_9` via a four-part block and cross-block pairwise verification assembled with `verifyWordList_of_pairwise`, and `isBinaryCode_explicitCode25_65_11` via `verifyWordList_codeWords25_65_11`.
- **Main lower bounds and corollaries** (`Papers/arxiv_2610_11609/MainResults.lean`):
  - `lower_bound_22_9` ($A_2(22, 9) \ge 84$), `lower_bound_24_9` ($A_2(24, 9) \ge 196$), `lower_bound_25_11` ($A_2(25, 11) \ge 65$), and `prop_improved_lower_bounds` (Proposition 3.1).
  - `lower_bound_23_10` ($A_2(23, 10) \ge 84$), `lower_bound_25_10` ($A_2(25, 10) \ge 196$), and `lower_bound_26_12` ($A_2(26, 12) \ge 65$) via parity extension.
  - `lower_bound_22_mul_9`, `lower_bound_24_mul_9`, and `lower_bound_25_mul_11` ($A_2(22 k, 9) \ge 84^k$, $A_2(24 k, 9) \ge 196^k$, $A_2(25 k, 11) \ge 65^k$).

## Module Structure

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2610_11609.lean` | Root export module importing all four submodules |
| `Papers/arxiv_2610_11609/Basic.lean` | Binary $(n, M, d)$ codes, nearest-neighbor decoding, Figure 1 example, parity extension/puncturing, and block concatenation |
| `Papers/arxiv_2610_11609/Verifier.lean` | MSB-first integer word decoding, fast 4-bit nibble popcount, and sound exhaustive pairwise verifier |
| `Papers/arxiv_2610_11609/Codes.lean` | Explicit $(22, 84, 9)$, $(24, 196, 9)$, and $(25, 65, 11)$ codes and kernel-checked distance certificates |
| `Papers/arxiv_2610_11609/MainResults.lean` | Proposition 3.1 lower bounds, parity-extended bounds, and multi-block compounding corollaries |
| `## Formalization Notes` | Formalization notes and discrepancy log (`arXiv:2610.11609v1`) |
