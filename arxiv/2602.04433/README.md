# Formalization of `arXiv:2602.04433v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chris J. Mitchell and Peter R. Wild, *New upper bounds for the period of a
negative orientable sequence* (`arXiv:2602.04433v3`), proving every mathematical definition, counting
lemma, subgraph constraint, and period upper bound in the preprint inside `namespace
Papers.arxiv_2602_04433`.

## Source & Attribution

- **Title**: *New upper bounds for the period of a negative orientable sequence*
- **Author(s)**: Chris J Mitchell, Peter R Wild
- **Copyright**: Copyright © 2026 Chris J Mitchell, Peter R Wild (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04433 (`arXiv:2602.04433v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

During formalization of Chris J. Mitchell and Peter R. Wild, *New upper bounds for the period of a
negative orientable sequence* (`arXiv:2602.04433v3`, source file
`Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex`), every main theorem — both Theorem 2.1
(recalling Theorem 3.5 of `[Mitchell25a]`) and Theorem 3.11 (the new period upper bounds) — and
every counting and subgraph lemma holds under the paper's stated hypotheses for all `n ≥ 2`. One
minor domain discrepancy remains in the preamble of Lemma 2.2 at `n = 1`:

* **Source location**: `Better_new_NOS_bounds_final_corrected_arXiv_w_bbl.tex:222–270` (Lemma 2.2).
* **Note**: The lemma preamble states `"Suppose n ≥ 1 and k > 2"`, whereas Definitions 2.4–2.7
  (`lines 183–216`) define `uniform`, `alternating`, `negatively-alternating`, `left-sns`, and
  `right-sns` tuples under the assumption `n ≥ 2` (and Lemma 2.2(xi) explicitly stipulates `n > 2`).
  When evaluated on `1`-tuples (`DeBruijnVertex (ZMod k) 1`):
  * **Lemma 2.2(iv)** (`lines 233–234`): Every `1`-tuple is vacuously both uniform and
    negatively-alternating, so the count is `k` rather than `1` (odd `k`) or `2` (even `k`).
    Witnessed over `ZMod 3` by `Papers.arxiv_2602_04433.lemma22_iv_n1_boundary` (`3 ≠ 1`).
  * **Lemma 2.2(vii)** (`lines 239–242`): No `1`-tuple is alternating (which requires two distinct
    constants `c₀ ≠ c₁`), so the count is `0` rather than `2` when `k` is even. Witnessed over
    `ZMod 4` by `Papers.arxiv_2602_04433.lemma22_vii_n1_boundary` (`0 ≠ 2`).
  * **Lemma 2.2(viii)–(x)** (`lines 243–261`): Definition 2.7 stipulates `n ≥ 2` for `left-sns` and
    `right-sns`, so at `n = 1` those classes are empty (`0` tuples). Consequently, the formulas in
    (viii) (`k`) and (ix) (`k - 1` for odd `k`, `k - 2` for even `k`) disagree with the empty
    `n = 1` count (witnessed over `ZMod 3` by `Papers.arxiv_2602_04433.lemma22_viii_n1_boundary`
    [`0 ≠ 3`] and `Papers.arxiv_2602_04433.lemma22_ix_n1_boundary` [`0 ≠ 2`]), whereas (x)'s
    formula `k^((n + 1) / 2) - k` evaluates to `k - k = 0` (matching `0` numerically while still
    relying on Definition 2.7's `n ≥ 2` scope).
* **Formalization**: All formulas in Lemma 2.2(i)–(x) hold verbatim under `2 ≤ n` (with parts
  (i)–(iii), (v), and (vi) also holding for `1 ≤ n`), and Lemma 2.2(xi) holds verbatim for `3 ≤ n`
  (with the `n = 2` boundary count `0` also formalized), as proved in
  `Papers/arxiv_2602_04433/TupleCounting.lean` and `Papers/arxiv_2602_04433/SnsCounting.lean`.

Additionally, `Papers/arxiv_2602_04433/RepairedPeriodBounds.lean` records strictly sharper auxiliary
bounds for two even-alphabet subcases (`two_mul_period_le_three_even_sharp`:
`2 * m ≤ k^3 - 4*k + 2`, and `two_mul_period_le_odd_even_sharp`:
`2 * m ≤ k^n - 6 * k^((n - 1) / 2) + 12`), while `Papers/arxiv_2602_04433/PeriodBounds.lean` proves
all bounds of Theorem 3.11 verbatim via the paper's `v3` arguments.

## Scope

All declarations are proved **under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s, zero external axioms, and zero custom hypotheses:

* **Canonical shared carriers**: `DeBruijnVertex`, `DeBruijnAdj`, `deBruijnDigraph`
  (`PaperLib.Combinatorics.Words.DeBruijn`), `Digraph.Subgraph`
  (`PaperLib.Combinatorics.Digraph.Subgraph`), and `ZMod k` (`Mathlib.Data.ZMod.Basic`).
* **Full paper coverage**: Definitions 2.1–2.10, Remarks 2.1–2.2, Theorem 2.1 (recalling
  Theorem 3.5 of `[Mitchell25a]`, `Papers.arxiv_2602_04433.period_le_mitchell25a`), Lemmas 2.2–2.4,
  Lemmas 3.1–3.2, Corollaries 3.3–3.4, Lemmas 3.5–3.7, Corollary 3.8, Lemma 3.9(i)–(iv), Lemma 3.10,
  Remark 3.1, and all six parts (covering all ten parity cases) of Theorem 3.11(i)–(iv)
  (`Papers.arxiv_2602_04433.period_le_of_isNegOrientableSeq`), together with exact evenness and
  non-truncation of every numerator in Theorem 3.11
  (`Papers.arxiv_2602_04433.even_periodBound_numerator`).
* **Non-vacuity & Table 2 witnesses**: Universal non-vacuity for every `k > 2` and `n ≥ 2`
  (`exists_nos_of_lt_k_two_le_n`), non-triviality (`isNegOrientableSeq_not_trivial`), odd-`n`/even-`k`
  alternating negasymmetric witness (`lemma22_vii_odd_even_witness`), and verified periodic sequences
  from Table 2 (`exists_nos_three_two` of period `3`, `exists_nos_four_two` of period `5`,
  `exists_nos_three_three` of period `10`). Section 4's discussion of Table 2 and existence of
  optimal periods for `n > 2` summarizes prior constructions and open questions rather than proving
  new theorems.

## Module Map

* `Papers/arxiv_2602_04433.lean`: Root module re-exporting all 14 paper modules.
* `Papers/arxiv_2602_04433/Defs.lean`: `ZMod k` 2-torsion characterizations, `negRevTuple`,
  `negRevSeq`, `biSliceVertex`, `IsNWindowSeq` (Def. 2.1), and `IsNegOrientableSeq` (Def. 2.2).
* `Papers/arxiv_2602_04433/Symmetries.lean`: Tuple symmetry predicates `IsNegasymmetric` (Def. 2.3),
  `IsUniform` (Def. 2.4), `IsAlternating` (Def. 2.5, Remark 2.1), `IsNegativelyAlternating`
  (Def. 2.6, Remark 2.2), `prefixVertex`, `suffixVertex`, `mkOfPrefixSuffix`, `IsLeftSns`, and
  `IsRightSns` (Def. 2.7).
* `Papers/arxiv_2602_04433/TupleCounting.lean`: Exact enumeration formulas and parity statements for
  Lemma 2.2(i)–(vii) and related symmetry intersections.
* `Papers/arxiv_2602_04433/SnsCounting.lean`: Exact enumeration formulas for left- and right-sns
  tuples (Lemma 2.2(viii)–(xi) and right-sns remark) and Lemma 2.3 (`card_not_isNegasymmetric`,
  `negDeBruijnSubgraph_arcCount_eq`).
* `Papers/arxiv_2602_04433/DeBruijnSubgraph.lean`: Bridge between `n`-tuples and edges of
  `deBruijnDigraph (ZMod k) (n - 1)` (order-`(n - 1)` de Bruijn digraph, Def. 2.8), subgraphs
  `negDeBruijnSubgraph` ($B_k^-(n - 1)$, Def. 2.9) and `negaSeqSubgraph` ($B^-(S, n)$, Def. 2.10),
  and Lemma 2.4 (`negaSeqSubgraph_arcCount`, `negaSeqSubgraph_inDegree_eq_outDegree`,
  `negaSeqSubgraph_le_negDeBruijnSubgraph`).
* `Papers/arxiv_2602_04433/DegreeConstraints.lean`: Sections 3.1–3.2 — Lemma 3.1, Lemma 3.2,
  Corollary 3.3, Corollary 3.4, Lemma 3.5, Lemma 3.6, Lemma 3.7, and Corollary 3.8.
* `Papers/arxiv_2602_04433/ConstraintInteractions.lean`: Characterization and counting of prefix/suffix
  overlap classes for Lemma 3.9(i)–(iii).
* `Papers/arxiv_2602_04433/Periodic4Interactions.lean`: Periodic-4 characterization and counting for
  Lemma 3.9(iv) (`U_out ∩ U_in`).
* `Papers/arxiv_2602_04433/HighLevelBound.lean`: Section 3.4 vertex-exclusion classes
  (`IsUnequalDegLeftVert`, `IsUnequalDegRightVert`, `IsParityVert`), overlap cardinalities, and
  Lemma 3.10 (`negaSeqSubgraph_arcCount_le_high_level`).
* `Papers/arxiv_2602_04433/OverlapCounts.lean`: Closed-form counts for `nonNegasymCount`,
  `uOutVertCount`, `uInVertCount`, `parityVertCount`, `maxUUInter`, `maxUPInter`, `maxPUInter`, and
  `maxPPInter` across all parity cases.
* `Papers/arxiv_2602_04433/PreliminaryBound.lean`: Complete proof of Theorem 2.1 (recalling
  Theorem 3.5 of `[Mitchell25a]`) for all `2 ≤ k` and `2 ≤ n` (`two_mul_period_le_mitchell25a`,
  `period_le_mitchell25a`).
* `Papers/arxiv_2602_04433/RepairedPeriodBounds.lean`: Strictly sharper auxiliary even-alphabet
  period bounds for `n = 3` (`two_mul_period_le_three_even_sharp`: `2 * m ≤ k^3 - 4*k + 2`) via
  out-degree deficit summation and `n > 4`, odd `n` (`two_mul_period_le_odd_even_sharp`:
  `2 * m ≤ k^n - 6*k^((n - 1) / 2) + 12`) via vertex-potential flow on deleted edges.
* `Papers/arxiv_2602_04433/PeriodBounds.lean`: Complete proof of Theorem 3.11(i)–(iv) in integer
  (`two_mul_period_le_of_isNegOrientableSeq`) and natural-number (`period_le_of_isNegOrientableSeq`,
  `period_le_two`, `period_le_three`, `period_le_four`, `period_le_gt_four`) form matching
  `arXiv:2602.04433v3` verbatim, plus numerator parity (`even_periodBound_numerator`).
* `Papers/arxiv_2602_04433/ExamplesAndErrata.lean`: Cyclic criterion
  (`isNegOrientableSeq_of_fin_cycle`), universal and concrete Table 2 non-vacuity witnesses,
  Lemma 2.2(vii) odd-`n`/even-`k` witness, and boundary witnesses at `n = 1` for Lemma 2.2.
