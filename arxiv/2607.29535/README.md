# On the Size of $h$-Fold Sumsets (`arXiv:2607.29535`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

- **Authors**: Shi-Qiang Chen and Quan-Hui Yang
- **Title**: *On the size of $h$-fold sumsets*
- **Source**: `arXiv:2607.29535v1` (dated `2026-07-31`; compiled TeX source `chenyang20260731.tex`)

## Formalization Notes

None.

All compiled definitions, lemmas, theorems, and corollaries in `chenyang20260731.tex`
(`arXiv:2607.29535`, dated `2026-07-31`, up to `\end{document}`) formalized directly without
mathematical statement discrepancies. Routine formalization conventions (such as casting
cardinalities to `ℤ` for truncated binomial arguments and `0`-indexing finite strict-record tables
on `Fin r`) are documented in the respective modules.

## Source & Attribution

- **Title**: *On the size of $h$-fold sumsets*
- **Author(s)**: Shi-Qiang Chen, Quan-Hui Yang
- **Copyright**: Copyright © 2026 Shi-Qiang Chen, Quan-Hui Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29535 (`arXiv:2607.29535`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no
`sorry` or custom axioms. Every formalizable definition, lemma, theorem, corollary, and derivation
proved in Sections 1–3 of `chenyang20260731.tex` is formalized, including the deduction of
Nathanson's tetrahedral family (`Theorem C` in Section 1 / Remark after Corollary 1). The classical
extremal bounds, open `Problem 1`–`Problem 3`, and the two historical background statements from
Nathanson (2025) cited in Section 1 (`Theorem A` for `h = 2` and `Theorem B` for `|A| = 3`) are
literature context neither proved nor invoked by the paper's arguments and are omitted.

## Modules

- `Papers/arxiv_2607_29535.lean` — Public umbrella module importing all submodules below.
- [`Basic.lean`](Papers/arxiv_2607_29535/Basic.lean) — Truncated binomial coefficients `Int.truncChoose`, generating-series
  extraction `PowerSeries.coeff_X_pow_mul_invOneSubPow`, shortest representation lengths
  `Finset.shortestRepLen` and `Finset.finiteRepLen`, affine invariance
  (`Finset.card_nsmul_image_affine`), and normalization (`Finset.exists_normalized_of_card_gt_one`).
- [`Theorem1.lean`](Papers/arxiv_2607_29535/Theorem1.lean) — Residue configurations `Finset.residueConfigs`, fiber
  quotients/defects, strict record tables `(recordCount, recordTime, recordValue)`, Section 2
  lemmas, and the general sumset cardinality theorem for normalized integer sets.
- [`PrefixPoly.lean`](Papers/arxiv_2607_29535/PrefixPoly.lean) — Incremental shortest-representation formulas under
  element insertion, parameters `Nat.splitQuot` and `Nat.splitRem`, and the prefix polynomial
  identities for `Polynomial.prefixSumPoly` and `Polynomial.stepPoly`.
- [`Theorem2.lean`](Papers/arxiv_2607_29535/Theorem2.lean) — Generating-function count of `Finset.regularUnion`, sharp
  necessary-and-sufficient characterization for `{0, 1, ..., s, a, b}`, the four-element
  specialization `{0, 1, a, b}`, Nathanson's tetrahedral family, and concrete separation witnesses.

## Source Correspondence

| Source item (`chenyang20260731.tex`) | Lean declaration(s) | Module |
|:--- |:--- |:--- |
| Section 1 affine invariance & normalization | `Finset.nsmul_image_affine`, `Finset.card_nsmul_image_affine`, `Finset.exists_normalized_of_card_gt_one` | `Basic.lean` |
| Section 1 `ℓ_A(n)` and truncated binomial `⟨x choose j⟩` | `Finset.shortestRepLen`, `Finset.finiteRepLen`, `Int.truncChoose` | `Basic.lean` |
| Section 1 `C_v`, `L_v`, `D_v`, `M_t(v)` & strict records | `Finset.residueConfigs`, `Finset.fiberQuotient`, `Finset.fiberDefect`, `Finset.minFiberDefect`, `Finset.recordTime`, `Finset.recordValue` | `Theorem1.lean` |
| Lemma 1 | `Finset.min_coeff_lt_of_shortestRepLen` | `Theorem1.lean` |
| Lemma 2 | `Finset.shortestRepLen_mul_add` | `Theorem1.lean` |
| Lemma 3 | `Int.ncard_Ico_add_le`, `Int.ncard_Ici_add_le` | `Theorem1.lean` |
| Theorem 1 | `Finset.card_nsmul_normalizedSet`, `Finset.card_nsmul_of_normalized`, `Finset.card_nsmul_eq_of_recordSpec` | `Theorem1.lean` |
| Lemma 4 | `Finset.finiteRepLen_insert_mul_add`, `Finset.shortestRepLen_insert_mul_add` | `PrefixPoly.lean` |
| Lemma 5 | `Finset.shortestRepLen_insert_eq_add`, `Finset.finiteRepLen_insert_eq_add` | `PrefixPoly.lean` |
| Lemma 6 | `Finset.shortestRepLen_insert_Icc_zero`, `Finset.finiteRepLen_insert_Icc_zero` | `PrefixPoly.lean` |
| Parameters `L_{s,N}`, `τ_{s,N}`, `P_{s,N}` | `Nat.splitQuot`, `Nat.splitRem`, `Polynomial.stepPoly` | `PrefixPoly.lean` |
| Lemma 7 | `Polynomial.prefixSumPoly_eq_expanded`, `Polynomial.one_sub_X_mul_prefixSumPoly`, `Polynomial.coe_prefixSumPoly_powerSeries` | `PrefixPoly.lean` |
| Lemma 8 | `Finset.card_regularUnion_eq` | `Theorem2.lean` |
| Theorem 2 | `Finset.card_nsmul_interval_pair_of_regular`, `Finset.card_nsmul_interval_pair_iff` | `Theorem2.lean` |
| Corollary 1 | `Finset.card_nsmul_zero_one_pair_of_regular`, `Finset.card_nsmul_zero_one_pair_iff` | `Theorem2.lean` |
| Theorem C & Remark | `Finset.card_nsmul_nathanson_family` | `Theorem2.lean` |

## Building

```bash
lake build
```
