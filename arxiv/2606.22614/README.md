# Formalization of `arxiv-2606.22614` (`arXiv:2606.22614v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Reference: Chakshu Gupta, *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter*, `arXiv:2606.22614v2` (`main.tex`).

All formal counterexamples and amended statements below are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `PaperLib.Combinatorics.OrigamiFlatFold.MiuraOri` and `Papers.arxiv_2606_22614`.

### Summary: Single-Row `1 × 3` Strip Exception

On an $m \times n$ Miura-ori pattern $M_{m,n}$, single-face flips *between* locally flat-foldable mountain–valley assignments (i.e., flips whose result remains locally flat-foldable, matching flips at strict local extrema for $m, n \ge 2$) correspond to single-cell height flips on `Combinatorics.Grid.heightFlipGraph` (equivalently `Combinatorics.Grid.recoloringQuotientGraph`, $R_3(G_{m,n}) / (\mathbb{Z}/3\mathbb{Z})$) whenever $(m \ge 2 \wedge n \ge 2)$ or $mn \le 2$.

On the $1 \times 3$ strip ($m = 1, n = 3$, $mn = 3$, and symmetrically $3 \times 1$), however, `OrigamiFlatFold.miuraOrigamiFlipGraph α₁ α₂ 1 3` is not isomorphic to `Combinatorics.Grid.heightFlipGraph 1 3`:
- Because a single-row $1 \times 3$ pattern has only two vertical creases and no horizontal creases, flipping the middle face $(0, 1)$ switches both creases simultaneously, which identifies the edge between the opposite corner gradients $h_{++}(0, j) = j$ and $h_{--}(0, j) = -j$ in mountain–valley space.
- Consequently, `OrigamiFlatFold.miuraOrigamiFlipGraph α₁ α₂ 1 3` is the complete graph $K_4$ on $4$ vertices (`3`-regular, diameter `1`), whereas `Combinatorics.Grid.heightFlipGraph 1 3` ($R_3(G_{1,3}) / (\mathbb{Z}/3\mathbb{Z})$) is the diamond graph $K_4 - e$ on $4$ vertices (degrees `2, 2, 3, 3`, minimum degree `2`, diameter `2`).

This discrepancy affects six statements in `arXiv:2606.22614v2` where `OFG(M_{m,n})` is treated as unconditionally isomorphic to $R_3(G_{m,n}) / (\mathbb{Z}/3\mathbb{Z})$ or isomorphic for all $mn \ge 3$. Each statement holds unconditionally on `Combinatorics.Grid.heightFlipGraph` (for its stated grid range) and holds on `OrigamiFlatFold.miuraOrigamiFlipGraph` under the sharp amended condition `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2` (or `2 ≤ m ∧ 2 ≤ n` for degree $\ge 2$ statements).

### Itemized Discrepancies and Repairs

### 1. Flip-Graph Isomorphism, Equation (1) (`main.tex:152-154`)

- **Source statement**: $\mathrm{OFG}(M_{m,n}) \cong R_3(G_{m,n}) / (\mathbb{Z}/3\mathbb{Z})$ for general $m, n$.
- **Counterexample witness**: `OrigamiFlatFold.not_isomorphic_miuraOrigamiFlipGraph_heightFlipGraph_one_three` shows `IsEmpty (miuraOrigamiFlipGraph α₁ α₂ 1 3 ≃g heightFlipGraph 1 3)`, supported by `OrigamiFlatFold.miuraOrigamiFlipGraph_one_three_eq_top` ($K_4$, diameter `1`) and `OrigamiFlatFold.diam_heightFlipGraph_one_three` (diameter `2`).
- **Amended formalization**: `Papers.arxiv_2606_22614.miuraFlipIsoHeight`, `Papers.arxiv_2606_22614.miuraFlipIsoHeightReal`, `Papers.arxiv_2606_22614.miuraFlipIsoRecoloringQuotient`, and `Papers.arxiv_2606_22614.miuraFlipIsoRecoloringQuotientReal` under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`.

### 2. Degree-Extrema Correspondence, Lemma 2.1 (`main.tex:169-172`)

- **Source statement**: For $mn \ge 3$, the degree of a vertex of $\mathrm{OFG}(M_{m,n})$ equals the number of strict local extrema of its height function $h$.
- **Counterexample witness**: `Papers.arxiv_2606_22614.degree_miuraOrigamiFlipGraph_one_three_ne_card_extrema` proves that on `1 × 3` ($mn = 3$), the assignment corresponding to `RectGridHeightFn.standard 1 3` has degree `3` in `miuraOrigamiFlipGraph` whereas `RectGridHeightFn.standard 1 3` has `2` strict local extrema (`Papers.arxiv_2606_22614.card_strictLocalExtremaSet_standard_one_three`).
- **Amended formalization**: `Papers.arxiv_2606_22614.degree_heightFlipGraph_eq_card_strictLocalExtremaSet` for all `3 ≤ m * n`, and `Papers.arxiv_2606_22614.degree_miuraOrigamiFlipGraph_eq_card_strictLocalExtremaSet` for `2 ≤ m ∧ 2 ≤ n`.

### 3. Minimum Degree Lemma, Lemma 3.1 (`main.tex:270-274`)

- **Source statement**: For $mn \ge 3$, every vertex of $\mathrm{OFG}(M_{m,n})$ has degree at least $2$, and degree $2$ occurs.
- **Counterexample witness**: `Papers.arxiv_2606_22614.not_exists_degree_two_miuraOrigamiFlipGraph_one_three` shows that no vertex of `miuraOrigamiFlipGraph α₁ α₂ 1 3` has degree `2`, since every vertex has degree `3` (`OrigamiFlatFold.degree_miuraOrigamiFlipGraph_one_three`).
- **Amended formalization**: On `Combinatorics.Grid.heightFlipGraph`, `Papers.arxiv_2606_22614.two_le_degree_heightFlipGraph` and `Papers.arxiv_2606_22614.degree_heightFlipGraph_standard_eq_two` hold for all `3 ≤ m * n`; on `OrigamiFlatFold.miuraOrigamiFlipGraph`, `Papers.arxiv_2606_22614.two_le_degree_miuraOrigamiFlipGraph` and `Papers.arxiv_2606_22614.exists_degree_two_miuraOrigamiFlipGraph` hold for `2 ≤ m` and `2 ≤ n`.

### 4. Flip-Distance Formula, Equation (3) (`main.tex:978-980`)

- **Source statement**: For vertices with height functions $h, h'$, $d_{\mathrm{OFG}}(h, h') = \frac{1}{2} \operatorname{disp}(h' - h)$.
- **Counterexample witness**: `Papers.arxiv_2606_22614.dist_miuraOrigamiFlipGraph_one_three_standard_neg` and `Papers.arxiv_2606_22614.not_dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff_one_three` prove that on `1 × 3`, the assignments lifted to `RectGridHeightFn.standard 1 3` and `-RectGridHeightFn.standard 1 3` have flip distance `1` in `miuraOrigamiFlipGraph` while `l1MedianDisp` of their halved difference equals `2`.
- **Amended formalization**: `Papers.arxiv_2606_22614.dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff` unconditionally, and `Papers.arxiv_2606_22614.dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff` (and real-angle `_real_`) under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`.

### 5. Diameter Lower Bound, Theorem 4.1 (`main.tex:985-998`)

- **Source statement**: $\operatorname{diam} \mathrm{OFG}(M_{m,n}) \ge D(m, n)$ for all $m, n \ge 1$.
- **Counterexample witness**: `Papers.arxiv_2606_22614.not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three` (and `_real_one_three`) proves `¬ (diagDispSum 1 3 ≤ (miuraOrigamiFlipGraph α₁ α₂ 1 3).diam)`, since `diagDispSum 1 3 = 2` (`Papers.arxiv_2606_22614.diagDispSum_one_three`) while `(miuraOrigamiFlipGraph α₁ α₂ 1 3).diam = 1` (`OrigamiFlatFold.diam_miuraOrigamiFlipGraph_one_three`).
- **Amended formalization**: `Papers.arxiv_2606_22614.diagDispSum_le_diam_heightFlipGraph` unconditionally for all $m, n$, and `Papers.arxiv_2606_22614.diagDispSum_le_diam_miuraOrigamiFlipGraph` (and `_real`) under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`.

### 6. Diameter $1$-Lipschitz Reduction, Proposition 4.2 (`main.tex:1038-1049`)

- **Source statement**: $\operatorname{diam} \mathrm{OFG}(M_{m,n}) = \max\{\operatorname{disp}(\phi) : \phi \text{ realisable}\}$.
- **Counterexample witness**: `Papers.arxiv_2606_22614.not_diam_miuraOrigamiFlipGraph_eq_sup_realizable_one_three` proves that `(miuraOrigamiFlipGraph α₁ α₂ 1 3).diam` (`= 1`) strictly differs from the supremum (`≥ 2`) of `l1MedianDisp` over halved height differences of locally flat-foldable assignments on `1 × 3`.
- **Amended formalization**: `Papers.arxiv_2606_22614.diam_heightFlipGraph_eq_sup_realizable` unconditionally, and `Papers.arxiv_2606_22614.diam_miuraOrigamiFlipGraph_eq_sup_realizable` under `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`.

## Source & Attribution

- **Title**: *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter*
- **Author(s)**: Chakshu Gupta
- **Copyright**: Copyright © 2026 Chakshu Gupta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22614 (`arXiv:2606.22614v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This directory formalizes Chakshu Gupta's paper *Height functions on the $m \times n$ Miura-ori flip graph: degree sequence and diameter* (`arXiv:2606.22614v2`, compiled source in `main.tex`) inside `namespace Papers.arxiv_2606_22614` (across 14 modules under `Papers/arxiv_2606_22614/`).

- **Standard Lean axioms only**: Every declaration in `Papers.arxiv_2606_22614` and its supporting `PaperLib` modules builds with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `megatheorem`s.
- **Canonical carriers**: Mountain–valley assignments, local Kawasaki/Maekawa flat-foldability, and the Miura-ori face-flip graph (`OrigamiFlatFold.miuraOrigamiFlipGraph`) live in `PaperLib.Combinatorics.OrigamiFlatFold.MiuraOri`, while rectangular-grid $3$-colorings, cyclic-shift quotients (`Combinatorics.Grid.recoloringQuotientGraph`), origin-normalized height functions (`Combinatorics.Grid.RectGridHeightFn`), the height-flip graph (`Combinatorics.Grid.heightFlipGraph`), $\ell_1$ median dispersion (`Combinatorics.Grid.l1MedianDisp`), grid order ideals, and $\nu$-chains live in `PaperLib.Combinatorics.Grid.{ThreeColoringHeight,OrderIdealShadow}`.
- **Repaired `1 × 3` strip boundary (`## Formalization Notes`)**: Six statements in `arXiv:2606.22614v2` (Equation (1), Lemma 2.1, Lemma 3.1, Equation (3), Theorem 4.1, and Proposition 4.2) require `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2` (or `2 ≤ m ∧ 2 ≤ n`) when stated for `OrigamiFlatFold.miuraOrigamiFlipGraph`, because on the `1 × 3` (and `3 × 1`) strip $\mathrm{OFG}(M_{1,3}) \cong K_4$ (`3`-regular, diameter `1`) whereas $R_3(G_{1,3})/(\mathbb{Z}/3\mathbb{Z}) \cong K_4 - e$ (degrees `2, 2, 3, 3`, minimum degree `2`, diameter `2`). All six statements hold unconditionally as stated on `Combinatorics.Grid.heightFlipGraph`, and for `miuraOrigamiFlipGraph` we formalize both explicit standard-Lean-axiom counterexamples at `1 × 3` and the repaired sharp theorems across the valid range; see [Formalization Notes](#formalization-notes).
- **Open Slowest-Chain Conjecture (Conjecture 4.6)**: The paper leaves the general diameter upper bound for $m \ge 3$ as an open conjecture (`main.tex:1219-1222`). We formalize the paper's full reduction unconditionally (Proposition 4.4 and Lemma 4.5), and prove the resulting diameter equality for `heightFlipGraph` and `miuraOrigamiFlipGraph` conditionally on explicit `Prop` hypothesis binders `Combinatorics.Grid.SlowestChainConjectureFor` and `Combinatorics.Grid.SlowestChainConjecture`.
- **Prose remarks & empirical enumerations**: Exhaustive computer checks cited in prose (`4 × 4`, `3 × 5`, `m ≤ 5`, `\min(m, n) ≤ 8`, `8 × 6`, `5 × 4` at `main.tex:124-133, 951-952, 1091-1095, 1203-1205, 1224-1225`) and the prose-only `Conclusion` section (Section 5, `main.tex:1242-1265`) are informal commentary rather than numbered theorems; every numbered lemma, theorem, proposition, corollary, equation, figure, and remark in Sections 2–4 is formalized.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Combinatorics.Grid.SlowestChainConjectureFor` and `Combinatorics.Grid.SlowestChainConjecture` (`PaperLib.Combinatorics.Grid.OrderIdealShadow`), passed as explicit `Prop` hypothesis binders in `Papers.arxiv_2606_22614.l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor`, `Papers.arxiv_2606_22614.l1MedianDisp_le_diagDispSum_of_slowestChainConjecture_max_min`, `Papers.arxiv_2606_22614.diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture`, `Papers.arxiv_2606_22614.diam_heightFlipGraph_eq_diagDispSum_of_global_conjecture`, `Papers.arxiv_2606_22614.diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture`, `Papers.arxiv_2606_22614.diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_global_conjecture`, `Papers.arxiv_2606_22614.diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_slowestChainConjecture`, and `Papers.arxiv_2606_22614.diam_miuraOrigamiFlipGraph_real_eq_diagDispSum_of_global_conjecture`.

## Module Architecture

| Module | Source Coverage | Key Declarations (`Papers.arxiv_2606_22614.*`) |
| --- | --- | --- |
| `Papers/arxiv_2606_22614/Defs.lean` | Core definitions (Sections 2–4) | `IsStrictLocalMax`, `IsStrictLocalMin`, `strictLocalExtremaSet`, `IsCornerCell`, `IsNonCornerEdgeCell`, `IsInteriorCell`, `coneHeightFn`, `antiConeHeightFn`, `cornerGradient`, `conePairRaw`, `conePairHeightFn`, `OnConePairRidge`, `IsIntOneLipschitz`, `diagDispSum` |
| `Papers/arxiv_2606_22614/Method.lean` | Section 2 (Equation (1), Lemma 2.1, Lemma 2.2, Corollary 2.3) | `miuraFlipIsoHeight`, `miuraFlipIsoRecoloringQuotient`, `heightFlipGraphNegIso`, `degree_heightFlipGraph_eq_card_strictLocalExtremaSet`, `degree_miuraOrigamiFlipGraph_one_three_ne_card_extrema`, `eq_coneHeightFn_of_unique_max`, `eq_antiConeHeightFn_of_unique_min`, `coneKappa_eq`, `degree_coneHeightFn`, `degree_antiConeHeightFn` |
| `Papers/arxiv_2606_22614/LowDegrees.lean` | Lemma 3.1, Theorem 3.2, Theorem 3.3, Theorem 3.4, Remark 3.13 (`A052913`) | `two_le_degree_heightFlipGraph`, `exists_degree_two_miuraOrigamiFlipGraph`, `not_exists_degree_two_miuraOrigamiFlipGraph_one_three`, `card_degree_two_heightFlipGraph`, `card_degree_two_miuraOrigamiFlipGraph`, `card_degree_three_heightFlipGraph`, `card_degree_three_miuraOrigamiFlipGraph`, `degree_eq_four_iff_two_min_two_max`, `card_rectGridHeightFn_three`, `card_miuraOri_three` |
| `Papers/arxiv_2606_22614/DegreeFourBoundaries.lean` | Lemma 3.5, Lemma 3.6, Proposition 3.7, Lemma 3.8 | `eq_inf'_add_rectGridDist`, `eq_sup'_sub_rectGridDist`, `isHeightFn_conePairRaw`, `IsAdmissibleConePair`, `twoMinTwoMaxEquivAdmissibleConePair`, `admissibleConePairCount_eq_zero_of_interior`, `strictLocalExtremaSet_subset_boundaryCells_of_twoTwo` |
| `Papers/arxiv_2606_22614/ConePairRidge.lean` | Lemma 3.10, Corollary 3.11 | `IsQualifyingOffRidgeCorner`, `isStrictLocalMax_conePairRaw_iff`, `strictLocalMaxSet_conePairRaw_eq`, `centralBlock`, `onConePairRidge_centralBlock_iff_aligned`, `onConePairRidge_centralBlock_iff_antiAligned`, `card_strictLocalMaxSet_conePairRaw_eq_central_add_boundary` |
| `Papers/arxiv_2606_22614/ConePairFamilies.lean` | General $k$-maxima cone pairs, grid symmetries, Figure 1 | `gridRowRevEquiv`, `gridColRevEquiv`, `gridSwapEquiv`, `admissibleConePairKCount`, `twoMinKMaxSet`, `card_twoMinKMax_eq_sum`, `strictLocalMinSet_figConePair`, `strictLocalMaxSet_figConePair`, `isAdmissibleConePair_figConePair` |
| `Papers/arxiv_2606_22614/DegreeFourFamilies.lean` | Theorem 3.9 nine-family split and $CC$-families | `BoundaryPairKind`, `twoMinTwoMaxFamily`, `card_twoMinTwoMaxSet_eq_sum_nineFamilies`, `card_twoMinTwoMaxFamily_cc_cc`, `card_twoMinTwoMaxFamily_cc_ce`, `card_twoMinTwoMaxFamily_cc_ee`, `card_twoMinTwoMaxFamily_ce_cc`, `card_twoMinTwoMaxFamily_ee_cc` |
| `Papers/arxiv_2606_22614/DegreeFourCount.lean` | Theorem 3.9 ($CE\|EE$, $EE\|CE$, $CE\|CE$, $EE\|EE$, total) | `card_twoMinTwoMaxFamily_ce_ee`, `card_twoMinTwoMaxFamily_ee_ce`, `card_twoMinTwoMaxFamily_ce_ce`, `card_twoMinTwoMaxFamily_ee_ee`, `card_degree_four_heightFlipGraph`, `card_degree_four_heightFlipGraph_int`, `card_degree_four_miuraOrigamiFlipGraph` |
| `Papers/arxiv_2606_22614/DegreeFiveLinearFamilies.lean` | Theorem 3.12 ($N_{CC}$, $N_{CI}$, $N_{EI}$, $N_{CE}$) | `sum_conePair3_cc`, `sum_conePair3_ci`, `sum_conePair3_ei`, `sum_conePair3_ei_expanded`, `sum_conePair3_ce` |
| `Papers/arxiv_2606_22614/DegreeFiveTwoEdgeFamilies.lean` | Theorem 3.12 ($N_{EE}$ same-side, perpendicular, opposite) | `sum_conePair3_ee_sameSide`, `sum_conePair3_ee_perp`, `sum_conePair3_ee_opp`, `sum_conePair3_ee` |
| `Papers/arxiv_2606_22614/DegreeFiveCount.lean` | Equation (2), $N_{II} = 0$, Theorem 3.12 total | `card_degree_five_split`, `sum_conePair3_ii`, `three_mul_card_twoMinKMaxSet_three`, `card_twoMinKMaxSet_three_eq`, `card_degree_five_heightFlipGraph`, `card_degree_five_miuraOrigamiFlipGraph` |
| `Papers/arxiv_2606_22614/DiameterBounds.lean` | Equation (3), Theorem 4.1, Proposition 4.2 (`heightFlipGraph`) | `halvedDiff`, `dist_heightFlipGraph_eq_l1MedianDisp_halvedDiff`, `maxLipschitzDisp`, `diam_heightFlipGraph_eq_sup_realizable`, `diam_heightFlipGraph_le_maxLipschitzDisp`, `dist_heightFlipGraph_standard_neg`, `diagDispSum_le_diam_heightFlipGraph`, `diagDispSum_two_left`, `diagDispSum_three_left`, `diagDispSum_four_left`, `diagDispSum_diag` |
| `Papers/arxiv_2606_22614/MonotoneReduction.lean` | Proposition 4.4, Lemma 4.5, Conjecture 4.6 (`heightFlipGraph`) | `rowSort`, `colSort`, `monotoneRearrangement`, `prop_monotone_rearrangement`, `finsetClosedNeighborFinset_simplicialInitialSegment_closed`, `lem_Ninit`, `isNuChain_sublevelChain`, `l1MedianDisp_le_diagDispSum_of_slowestChainConjectureFor`, `diam_heightFlipGraph_eq_diagDispSum_of_slowestChainConjecture`, `diam_heightFlipGraph_eq_diagDispSum_of_global_conjecture` |
| `Papers/arxiv_2606_22614/DiameterReduction.lean` | Proposition 4.3, Miura-ori bridges, `1 × 3` refutations | `twoRowCycleEquiv`, `l1MedianDisp_le_two_row_bound`, `diam_heightFlipGraph_two_left`, `diam_miuraOrigamiFlipGraph_two_left`, `dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff`, `diagDispSum_le_diam_miuraOrigamiFlipGraph`, `diam_miuraOrigamiFlipGraph_eq_sup_realizable`, `diam_miuraOrigamiFlipGraph_eq_diagDispSum_of_slowestChainConjecture`, `not_diagDispSum_le_diam_miuraOrigamiFlipGraph_one_three`, `not_dist_miuraOrigamiFlipGraph_eq_l1MedianDisp_halvedDiff_one_three`, `not_diam_miuraOrigamiFlipGraph_eq_sup_realizable_one_three` |

## Upstream `PaperLib` Modules Used

- `PaperLib/Combinatorics/Grid/ThreeColoringHeight.lean`: $\ell_1$ median dispersion, graph and rectangular-grid height functions, the Cereceda–van den Heuvel–Johnson proper $3$-coloring cyclic-shift quotient, connectedness, and flip-distance metric.
- `PaperLib/Combinatorics/Grid/OrderIdealShadow.lean`: Grid order ideals, vertex-isoperimetric shadow profile `orderIdealShadowMin`, simplicial initial segments, $\nu$-chains, `SlowestChainConjectureFor`, `SlowestChainConjecture`, unconditional base cases (`n = 1` and `2 × 2`), and the wide-orientation counterexample `orderIdealShadowMin_lt_simplicialInitialSegment_three_four` on $G_{3,4}$ (`main.tex:1208-1210`).
- `PaperLib/Combinatorics/OrigamiFlatFold/MiuraOri.lean`: Alternating Miura-ori vertex angles, local flat-foldability, face-flip graph `miuraOrigamiFlipGraph`, the Ginepro–Hull bijection onto `RectGridHeightFn`, the flip-graph isomorphism onto `heightFlipGraph` for `(2 ≤ m ∧ 2 ≤ n) ∨ m * n ≤ 2`, and the `1 × 3` ($K_4$ vs. $K_4 - e$) non-isomorphism counterexample.
