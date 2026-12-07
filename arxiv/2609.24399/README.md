# Completing the Existence Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$ (`arXiv:2609.24399`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$* (`arXiv:2609.24399`), resolving the remaining open case $k = 5$, $n \equiv 0 \pmod 4$ ($n \ge 8$) and completing the necessary-and-sufficient existence classification of diagonal integer relative Heffter arrays $\mathrm{H}_k(n;k)$ for all $3 \le k \le n$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Lorenzo Mella, *Completing the Existence Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$*, `arXiv:2609.24399` (2026-09-21), `main.tex`.

None.

## Source & Attribution

- **Title**: *Completing the Existence Problem for Integer Relative Heffter Arrays $\mathrm{H}_k(n;k)$*
- **Author(s)**: Lorenzo Mella
- **Copyright**: Copyright © 2026 Lorenzo Mella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.24399 (`arXiv:2609.24399v1`, submitted 2026-09-21); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Complete formalization of all definitions, constructions, worked examples ($\mathrm{H}_5(8;5)$, $\mathrm{H}_5(12;5)$, $\mathrm{H}_5(16;5)$, and $\mathrm{H}_5(20;5)$), necessary conditions, prior classification results for $k \neq 5$ and $k = 5, n \not\equiv 0 \pmod 4$, the main existence theorem for $\mathrm{H}_5(n;5)$ ($n \equiv 0 \pmod 4$, $n \ge 8$), and the complete diagonal classification corollary ($3 \le k \le n$) in `main.tex`.

## Module Structure & Source Correspondence

| Module (`Papers/arxiv_2609_24399/`) | Source Location (`main.tex`) | Formalized Mathematical Content |
| --- | --- | --- |
| `SporadicArrays.lean` | Section 1 (,  base cases) | Explicit sporadic $8 \times 8$ and $12 \times 12$ integer relative Heffter arrays $\mathrm{H}_5(8;5)$ (`heffter5Order8`) and $\mathrm{H}_5(12;5)$ (`heffter5Order12`) with decidable support and zero-sum verification. |
| `RowOrderings.lean` | Section 2 (lines 265–271, 361, 411) | Positive and negative main-diagonal row/column index orderings $P$ (`posRowOrder`) and $N$ (`negRowOrder`), partition equivalence `posNegRowEquiv`, and off-tridiagonal spacing theorems. |
| `AuxiliaryBlocks.lean` | Section 2 (lines 272–287, 313–326) | Main-diagonal index permutation $\pi$ (`diagPerm`), auxiliary blocks $Q(a)$ (`qBlock`) and $T(a)$ (`tBlock`), and injective submatrix block embedding (`embedBlock`). |
| `DiagonalMagnitudes.lean` | Section 2 (, lines 265–296, 369, 418) | Main-diagonal magnitude sequences $E$ (`posDiagAbs`) and $F$ (`negDiagAbs`), and the main-diagonal substituted array $B$ (`heffterSubstB`) with three-diagonal support and support finset characterization. |
| `DiagonalSubstitution.lean` | Section 2 (, lines 295–310) | Exact signed row and column sum formulas for $B$ across all index classes in both residue cases $n \equiv 0 \pmod 8$ and $n \equiv 4 \pmod 8$. |
| `CaseModZero.lean` | Section 2 (lines 329–372, ) | General construction `heffter5Mod0` inserting $-Q(8r+1)$, $-Q(8r+3)^\top$, $Q(8r+5)$, and $Q(8r+7)^\top$ for $n \equiv 0 \pmod 8$ ($n \ge 16$), proof of `IsIntRelativeHeffterArray`, and worked example `heffter5Order16` ($n = 16$). |
| `CaseModFour.lean` | Section 2 (lines 373–421, ) | General construction `heffter5Mod4` inserting $-T(1)$, $-T(4)^\top$, $T(7)$, $T(10)^\top$ together with $Q$-blocks for $n \equiv 4 \pmod 8$ ($n \ge 20$), proof of `IsIntRelativeHeffterArray`, entrywise agreement with Example 2.2 at $n = 20$ (`heffter5Mod4_twenty`), and worked example `heffter5Order20`. |
| `MainTheorems.lean` | Section 1 (, Theorem, , Corollary) | Necessary conditions (`prop_nec_relative_one`, `prop_nec_relative_two`, `prop_nec_relative_three`), prior characterization (`cmpp_diag_existence_iff_ne_five`, `cmpp_five_of_not_mod_four_zero`), main theorem (`exists_intRelativeHeffterArray_five_of_mod_four_zero`), and full classification corollary (`exists_intRelativeHeffterArray_diag_iff`). |
| `../arxiv-2609.24399.lean` | Full paper | Top-level module re-exporting the entire formalization. |
