# The Inverse Reduction Map of a Symplectic Column by Decreasing the Rank by One

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Olga Azenhas, *"The inverse reduction map of a symplectic column by decreasing the rank by one"* (`arXiv:2607.25976`, `2026-07-28`, compiled TeX lines 1–2553 up to `\end{document}` in `azenhas_reducrank-submit-28-7-26.tex`).

## Source & Attribution

- **Title**: *The inverse reduction map of a symplectic column by decreasing the rank by one*
- **Author(s)**: Olga Azenhas
- **Copyright**: Copyright © 2026 Olga Azenhas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25976 (`arXiv:2607.25976v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled definitions, propositions, corollaries, theorems, and worked examples of `arXiv:2607.25976` are formalized in Lean 4.

## Canonical Representation & Indexing Conventions

- **Columns & Tableaux**: Single-column semistandard Young tableaux of height `l` over alphabet `{0, ..., 2 * n - 1}` are represented on the canonical `TauCeti.BoundedSSYT (2 * n) (YoungDiagram.vertical l)` carrier (`0`-indexed rows `0 ≤ i < l` and `0`-indexed entries `0 ≤ T.1 i 0 < 2 * n`), bridged bijectively to `l`-element subsets of `Finset.range (2 * n)` via `SymplecticTableau.ofColFinset`, `SymplecticTableau.toColFinset`, and `SymplecticTableau.colFinsetEquiv`.
- **1-Indexed vs. 0-Indexed Translation**: Adding `1` converts a `0`-indexed Lean entry `x` (or row index `i`) to the source paper's `1`-indexed entry `x + 1 ∈ {1, ..., 2n}` (or row `k = i + 1`). Consequently:
  - King symplecticity `G(k, 1) ≥ 2k - 1` (`1 ≤ k ≤ l`) becomes `2 * i ≤ T.1 i 0` (`SymplecticTableau.IsSymplectic`).
  - Parity swaps under `+ 1`: `1`-indexed even (`b ∈ 2ℤ`) corresponds to `0`-indexed odd (`¬ Even b`), and `1`-indexed odd (`b ∉ 2ℤ`) corresponds to `0`-indexed even (`Even b`).
  - The parity-swapping involution is `SymplecticTableau.paritySwap` on `ℕ` (swapping `2k ↔ 2k + 1`) and `SymplecticTableau.paritySwapInt` on `ℤ` (`1`-indexed convention), intertwined by `coe_paritySwap_add_one`.

## Shared Library Prerequisites (`PaperLib`)

Paper-independent definitions and foundational lemmas for King symplectic tableaux, single-column combinatorial $R$-matrices, and Watanabe's reduction decomposition live in:

- `PaperLib.Combinatorics.Young.SymplecticTableau`: parity involution, King symplecticity on `TauCeti.BoundedSSYT`, non-symplectic minimal violations, finset column equivalence, and canonical symplectic witnesses.
- `PaperLib.Combinatorics.Young.ColumnRMatrix`: Nakayashiki–Yamada greedy single-column combinatorial $R$-matrix `columnRMatrix`, involutivity, subset-containment law, and Watanabe's interval-shift (`camel`) identities.
- `PaperLib.Combinatorics.Young.SymplecticReduction`: Watanabe's recursive removal subword `remFinset`, reduction map `redFinset` / `redCol`, parity-pair invariance, and symplecticity/fixed-point characterizations.
- `PaperLib.Combinatorics.Young.IntervalReduction`: `redFinset` behavior on contiguous prefix and union-interval sets (`redFinset_range`, `redFinset_union_Icc`).
- `PaperLib.Combinatorics.Young.ReductionComposition`: splitting/complement maps (`colSplitTop`, `colAppendTop`, `colK`, `colKInv`), Watanabe's 7-step composition decomposition `thm_composition`, and injectivity of `redCol`.

## Paper Section-to-Module Mapping (`Papers/arxiv_2607_25976/`)

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §2.2 Def. `def:s`, Def. `def:symp`, Prop. `prop:symplectic1`, Cor. `symplecticcolumn` | `SymplecticColumns.lean` | `paritySwapInt_involution`, `isSymplectic_oneIndexed_iff`, `prop_symplectic1_1`–`prop_symplectic1_5`, `cor_symplecticcolumn_a`–`cor_symplecticcolumn_d` |
| §3 Def. `def:rem`, Prop. `prop:rem`, Cor. `empty0`, Examples, Prop. `prop:redu` | `SymplecticColumns.lean` | `remFinset_recursion_eq`, `remCol_eq`, `prop_rem_1`–`prop_rem_3`, `cor_empty0_1`–`cor_empty0_4`, `ex_rem_6_to_12`, `ex_rem_1_to_5`, `prop_redu_1`–`prop_redu_3` |
| §4.1 Combinatorial $R$-matrix definition & Examples 1–3 | `SymplecticColumns.lean` | `columnRMatrix_involutive_pair`, `ex_rmatrix_4_1`–`ex_rmatrix_4_3` |
| §4.2 Prop. `prop:collect`, Prop. `mapsteps`, Thm. `thm:composition`, Examples | `SymplecticColumns.lean` | `prop_collect_1`–`prop_collect_3_camel_inv`, `prop_mapsteps`, `thm_composition_zero`–`thm_composition_injective`, `ex_watanabe_4_1`–`ex_watanabe_4_2` |
| §4.3 Complement-interval $R$-matrix & suffix-interval structural theory | `ReductionSuffix.lean` | `columnRMatrixFinset_complement_interval`, `exists_interval_suffix_of_redFinset`, `hasParityFixedSuffix_iff`, `maxSuffixIntervalLen_spec`, `bBarFinset`, `isSymplecticFinset_bBarFinset`, `bBar_suffix_decomposition` |
| §4.3 Prop. `prop:surjective`, inverse `redu⁻¹`, bijection | `Surjectivity.lean` | `maxSuffixIntervalLenFinset`, `invRedFinset`, `invRedFinset_no_suffix_spec`, `invRedFinset_suffix_spec`, `invRedCol`, `redCol_invRedCol`, `invRedCol_redCol`, `prop_surjective`, `invRedColEquiv` |
| §4.3 Thm. `inversemaps` (`\eqref{inversefactorization}`) & $\bigwedge, \bigvee$ inverses | `InverseFactorization.lean` | `opWedge`, `opWedgeInv`, `opVee`, `opVeeInv`, `op_wedge_vee_inverse_laws`, `thm_inversemaps_succ`, `thm_inversemaps` |
| §4.3 `\eqref{t=1} = \eqref{inducxx}`, Main Thm. `th:main`, §4.4 Illustration (`n=9, t=6, l=10`) & witnesses | `MainTheorem.lean` | `invRedFinset_card_one_eq_induc`, `thm_main_part1`–`thm_main_part4_suffix`, `thm_main`, `ex_illustration_n9_t6_l10`, `nonvacuity_main_theorem_branches` |
