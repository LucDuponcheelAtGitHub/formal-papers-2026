# Embedding Equitable Rectangles (`arXiv:2606.26335`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amin Bahmanian and Anna Johnsen-Yu, *Embedding Equitable Rectangles* (`arXiv:2606.26335v1`), built on `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records three repairable statement discrepancies in Amin Bahmanian and Anna Johnsen-Yu, *Embedding Equitable Rectangles* (`arXiv:2606.26335v1`, `arXiv_Embedding_Equitable_Rectangles.tex`). All counterexamples, amended statements, and downstream theorems below are formalized and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv_2606_26335/`.

### 1. Swapped `r = n` / `s = n` Lower-Bound Guards and `J ⊆ [s]` Index Set

- **Source location**: `arXiv_Embedding_Equitable_Rectangles.tex:121-122` (definition of equitable `ρ`-Latin rectangle), `229` and `609` (Corollaries 1.4 and 3.2), and `649-651` (Corollary 3.3).
- **Note**:
  1. Lines 121–122 write the row and column lower bounds as
     `|M_ℓ^i| ≥ ⌊ρ_ℓ/n⌋ if r = n` and `|^j M_ℓ| ≥ ⌊ρ_ℓ/n⌋ if s = n`.
     Row `i` has length `s` (so row counts are constrained from below only when `s = n`, i.e., full rows), and column `j` has length `r` (so column counts are constrained from below only when `r = n`, i.e., full columns).
  2. Corollaries 1.4 (line 229) and 3.2 (line 609) quantify over `J ⊆ [s]` while stating the result for an `r × n` rectangle (where `s = n`, so `J ⊆ [n]`).
- **Formal check under literal definition (`IsEquitableRhoLatinRectLiteral`)**:
  - `Papers.arxiv_2606_26335.literal_main1_counterexample` (`Errata.lean`) exhibits a `3 × 4` array `errataMain1Rect` (`n = 4, k = 5, ρ = (5, 3, 3, 3, 2)`) satisfying all standing parameters, `IsEquitableRhoLatinRectLiteral`, and both conditions of Corollaries 1.4 and 3.2, yet admitting no `4 × 4` equitable `ρ`-Latin square extension because row `0` contains `0` copies of symbol `0` while `⌊5/4⌋ = 1`.
  - `Papers.arxiv_2606_26335.literal_cor_ndivrhoi_hall_vacuous` (`Errata.lean`) proves that for every `0 < n` and `r < n`, no `r × n` array on `Fin n` with `ρ = (n, ..., n)` satisfies `IsEquitableRhoLatinRectLiteral`, rendering Corollary 3.3 vacuous for `r < n`.
  - `Papers.arxiv_2606_26335.main2_literal` (`Errata.lean`) verifies that Theorem 1.3 itself holds verbatim even under `IsEquitableRhoLatinRectLiteral`, because necessity (`main2_necessity`) does not use the rectangle lower bounds and sufficiency (`main2_sufficiency_of_upper`) uses only the row/column upper bounds (deducing the full-row/full-column lower bounds automatically from equation (2) when `s = n` or `r = n`).
- **Resolution**: `IsEquitableRhoLatinRect` (`Defs.lean`) swaps the guards to `s = n` for rows and `r = n` for columns (matching complete rows and columns), and `cor_main1` (`Consequences.lean`) quantifies over `J : Finset (Fin n)`. With this repair, `main2`, `cor_main1`, `cor_ndivrhoi_hall`, `hall_of_cor_ndivrhoi_hall`, `cor_ndivrhoi_ryser`, and `ryser_of_cor_ndivrhoi_ryser` all hold non-vacuously (`nonvacuity_standing_main2`, `nonvacuity_standing_cor_main1`).

### 2. Omitted `(n - r)` and `(n - s)` Divisors in Lemma 2.1

- **Source location**: `arXiv_Embedding_Equitable_Rectangles.tex:378-379` (Lemma 2.1 statement) and `480-482` (proof).
- **Note**: Lines 378–379 state `|T_ℓ^{r+1}| ≈ (n - r) ρ_ℓ / n` and `|^{s+1} T_ℓ| ≈ (n - s) ρ_ℓ / n`, omitting the normalization divisors `(n - r)` and `(n - s)` on the left-hand side and omitting the existence guards `r < n` and `s < n` for the extra row `r + 1` and column `s + 1` in the `min{n, r + 1} × min{n, s + 1}` array. In line 480, `a_ℓ + (n - r) ⌊ρ_ℓ / n⌋` lies in `[(n - r) ⌊ρ_ℓ/n⌋, (n - r) ⌈ρ_ℓ/n⌉]`, which is equivalent to `|T_ℓ^{r+1}| / (n - r) ≈ ρ_ℓ / n`, whereas `⌊(n - r) ρ_ℓ / n⌋` can be strictly larger than `(n - r) ⌊ρ_ℓ / n⌋`.
- **Formal refutation (`Claim1LiteralCond`)**:
  - `Papers.arxiv_2606_26335.literal_claim1_counterexample` (`Errata.lean`) constructs a `2 × 4` equitable `ρ`-Latin rectangle `errataClaim1Rect` with `n = 5, k = 4, ρ = (7, 7, 7, 4)` and feasible sequence `(errataClaim1A, errataClaim1B) = ((0, 1, 2, 3), (0, 0, 1, 1))` satisfying all hypotheses of Lemma 2.1, and proves that no `3 × 5` multi-array `T` can satisfy the literal unnormalized condition `Claim1LiteralCond` (symbol `0` appears at least `4` times in the first `2` rows and therefore at most `7 - 4 = 3` times in row `2`, whereas `⌊3 · (7 / 5)⌋ = 4`).
- **Resolution**: `claim1_validMultiCompletion` and `claim1` (`Claim1.lean`) state and prove the normalized bounds `|T_ℓ^{r+1}| / (n - r) ≈ ρ_ℓ / n` (when `r < n`) and `|^{s+1} T_ℓ| / (n - s) ≈ ρ_ℓ / n` (when `s < n`).

### 3. Parameter Range and Step Normalization in Lemma 2.2

- **Source location**: `arXiv_Embedding_Equitable_Rectangles.tex:488` and `586` (Lemma 2.2 statement and proof).
- **Note**:
  1. Line 488 states `For v ∈ [n - r] and w ∈ [n - s]`, which requires `r < n` and `s < n`: whenever `r = n` or `s = n` (allowed by the standing hypothesis `min{r, s} < n, max{r, s} ≤ n`), the interval `1 ≤ v ≤ n - r` is empty (`Papers.arxiv_2606_26335.claim2_literal_range_empty_of_eq` in `Errata.lean`). Using the lower bounds `min 1 (n - r) ≤ v ≤ n - r` and `min 1 (n - s) ≤ w ≤ n - s` covers both `r < n`, `r = n`, and the `r = s = 0` specialization at line 598 (Corollary 3.1).
  2. Line 586 writes `|Q_ℓ^{r+v+1}| ≈ q^{r+v+1} ρ_ℓ / n` without dividing by `q^{r+v+1}` (compare equation (5) at line 519, which normalizes by `q^{r+v+1}`). `Papers.arxiv_2606_26335.claim2_step_unnormalized_false` and `claim2_step_normalized_holds` (`Errata.lean`) record the scalar distinction for `|Q_ℓ^{r+v+1}| = 0, q^{r+v+1} = 2, ρ_ℓ = 4, n = 5`.
- **Resolution**: `claim2_of_base` (`Claim2.lean`) proves Lemma 2.2 for all `min 1 (n - r) ≤ v ≤ n - r` and `min 1 (n - s) ≤ w ≤ n - s` (for all `0 ≤ r, s ≤ n`), preserving the normalized invariant `IsValidMultiCompletion` (`approxEq_split_rem`).

## Source & Attribution

- **Title**: *Embedding Equitable Rectangles*
- **Author(s)**: Amin Bahmanian, Anna Johnsen-Yu
- **Copyright**: Copyright © 2026 Amin Bahmanian, Anna Johnsen-Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26335 (`arXiv:2606.26335v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, intermediate constructions, Lemma 2.1, Lemma 2.2, Theorem 1.3, Theorem 1.1 (Hall's theorem), Theorem 1.2 (Ryser's theorem), Corollaries 1.4 and 3.2, Corollary 3.1 (the `r = s = 0` existence corollary), Corollaries 3.3 and 3.4, the Section 3 definitions (`L_ρ(n)`, equitable `(a, b)`-Sudoku `ρ`-Latin squares, Gerechte frameworks and equitable `ρ`-realizability), and Figure 1.
- **Statement Repairs (`## Formalization Notes`)**: Three minor typographical discrepancies in the source statements (swapped `r = n`/`s = n` lower-bound guards with `J ⊆ [s]` in the `s = n` corollary, omitted `(n - r)`/`(n - s)` denominators in Lemma 2.1, and `v ∈ [n - r]`, `w ∈ [n - s]` bounds / normalization at one step of Lemma 2.2) are documented in `## Formalization Notes` with explicit Lean counterexamples and amended theorems in `Errata.lean`, `Claim1.lean`, `Claim2.lean`, and `Consequences.lean`. Theorem 1.3 also holds verbatim under the literal definition (`main2_literal`).
- **Open Problems**: Section 3 poses three unproved research problems (Problems 3.5, 3.6, and 3.7, `arXiv_Embedding_Equitable_Rectangles.tex:669-671, 703-705, 710-712`) concerning bounds on `L_ρ(n)`, equitable `(a, b)`-Sudoku completions, and characterizing equitably `ρ`-realizable Gerechte frameworks; the underlying definitions and Figure 1 (`12 × 12` equitable `(3, 4)`-Sudoku `ρ`-Latin square) are formalized in `Gerechte.lean`.

## Module Map

| File | Mathematical content | Key declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2606_26335.lean` | Root module re-exporting all submodules | Imports `Defs` through `Errata` |
| `Papers/arxiv_2606_26335/Defs.lean` | Standing parameters, counts, equitable `ρ`-Latin rectangles/squares/quasigroups | `IsEquitableProfile`, `IsStandingParams`, `IsEquitableRhoLatinRect`, `IsEquitableRhoLatinSquare`, `IsEquitableRhoQuasigroup` |
| `Papers/arxiv_2606_26335/FeasibleSeq.lean` | Free/forced symbols, saturation counters, feasible sequences, degree targets | `etaRow`, `etaCol`, `etaSymRow`, `etaSymCol`, `IsFeasibleSeq`, `fSeq` |
| `Papers/arxiv_2606_26335/MultiArrays.lean` | Multi-arrays, cell weights, inductive invariant, square extraction | `multiRowWeight`, `multiColWeight`, `IsValidMultiCompletion`, `multiToSquare`, `IsValidMultiCompletion.exists_square` |
| `Papers/arxiv_2606_26335/Necessity.lean` | Transpose symmetries, equation (2) equivalence, Section 2.2 necessity | `arrayTranspose`, `ncond2_row_iff`, `ncond2_col_iff`, `main2_necessity` |
| `Papers/arxiv_2606_26335/Claim2.lean` | Multi-array splitting via Nash-Williams' laminar rounding (Lemma 2.2) | `multiTranspose`, `claim2_of_base`, `exists_square_of_valid_initial_multiCompletion` |
| `Papers/arxiv_2606_26335/Gerechte.lean` | Counting `L_ρ(n)`, equitable `(a, b)`-Sudoku, Gerechte designs, Figure 1 | `equitableLatinSquareCount`, `IsEquitableRhoSudoku`, `isEquitableRhoSudoku_iff_isSudoku`, `GerechteFramework`, `IsEquitablyRhoRealizable`, `figGerechteSquare`, `isEquitableRhoSudoku_figGerechte` |
| `Papers/arxiv_2606_26335/Claim1.lean` | Initial multi-array via Ore's bipartite `f`-factor theorem (Lemma 2.1), Lemma 2.2, sufficiency | `claim1_validMultiCompletion`, `claim1`, `claim2`, `main2_sufficiency_of_upper`, `main2_sufficiency` |
| `Papers/arxiv_2606_26335/Consequences.lean` | Theorem 1.3, Corollary 3.1, repaired Corollaries 1.4/3.2, Hall/Ryser (Theorems 1.1/1.2, Corollaries 3.3/3.4), witnesses | `main2`, `exists_equitableRhoLatinSquare`, `cor_main1`, `cor_ndivrhoi_hall`, `hall_of_cor_ndivrhoi_hall`, `cor_ndivrhoi_ryser`, `ryser_of_cor_ndivrhoi_ryser`, `nonvacuity_standing_main2` |
| `Papers/arxiv_2606_26335/Errata.lean` | Counterexamples and boundary checks for source discrepancies | `literal_main1_counterexample`, `literal_cor_ndivrhoi_hall_vacuous`, `main2_literal`, `literal_claim1_counterexample`, `claim2_step_unnormalized_false` |

## Canonical Shared Infrastructure

- `PaperLib.Combinatorics.Network.MatrixRounding`: `FloorRing.ApproxEq` for the `x ≈ y` relation (`⌊y⌋ ≤ x ≤ ⌈y⌉`).
- `PaperLib.Combinatorics.Network.LaminarRounding`: `Finset.IsLaminar` and Nash-Williams' two-laminar-family rounding theorem `Finset.exists_subset_floor_le_card_inter_le_ceil` (proved under standard Lean axioms via `TauCeti.exists_integerRounding_isCirculation`).
- `PaperLib.Combinatorics.GraphFactor.BipartiteFactor`: Ore's bipartite `f`-factor characterization `Graph.IsBipartition.hasFFactor_iff_ore` on `Graph.ofBiadjMatrix`.
- `PaperLib.Combinatorics.LatinSquare.Basic`: `IsLatinRectangle`, `IsLatinSquare`, `LatinSquare`, `LatinSquare.ofIsLatinRectangle`, and `LatinSquare.add`.

## Verification

```bash
lake build PaperLib.Combinatorics.Network.LaminarRounding
lake exe axioms --module Papers.arxiv_2606_26335 PaperLib.Combinatorics.Network.LaminarRounding
```
