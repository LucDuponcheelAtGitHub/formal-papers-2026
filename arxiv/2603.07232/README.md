# Formalization of `arXiv:2603.07232`: *On distance integral and distance Laplacian integral graphs*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source verified: `main_after_referee.tex` (`arXiv:2603.07232`).

### 1. Lemma 2.1: Omitted `k = 0` Eigenvalue `2` of `C_n`

- **Source location**: `main_after_referee.tex`, lines 64–69 (Lemma 2.1).
- **Note**: The statement lists the adjacency spectrum of `C_n` as `\{2\cos(2k\pi/n) : k = 1, 2, \dots, n - 1\}`, omitting the `k = 0` regular eigenvalue `2 = 2\cos(0)`.
- **Lean counterexample**: `Papers.arxiv_2603_07232.counterexample_lemma1_cycleGraph` in [`DistanceIntegral.lean`](Papers/arxiv_2603_07232/DistanceIntegral.lean), proving that `2` is a root of `((SimpleGraph.cycleGraph 3).adjMatrix ℝ).charpoly` while `2\cos(2k\pi/3) = -1` for `k = 1, 2`.
- **Amended formalization**: `Papers.arxiv_2603_07232.charpoly_adjMatrix_cycleGraph` and `Papers.arxiv_2603_07232.roots_charpoly_adjMatrix_cycleGraph` in [`Spectra.lean`](Papers/arxiv_2603_07232/Spectra.lean) sum over all `k : Fin n` (`k = 0, 1, \dots, n - 1`).

### 2. Theorem 2.8: Omitted Simple Eigenvalue `p - 2` of `K_{p,p} \nabla C_n`

- **Source location**: `main_after_referee.tex`, lines 203–208 (Theorem 2.8).
- **Note**: The distance spectrum of `K_{p,p} \nabla C_n` on `2p + n` vertices is stated with only `2p - 2 + (n - 1) + 2 = 2p + n - 1` eigenvalues, omitting the simple eigenvalue `p - 2` coming from the symmetric-part equitable quotient matrix `(2p - 2) - p = p - 2`.
- **Lean counterexample**: `Papers.arxiv_2603_07232.counterexample_theorem3_bipartiteCycleJoinGraph` in [`DistanceIntegral.lean`](Papers/arxiv_2603_07232/DistanceIntegral.lean), proving that `0` (the value of `p - 2` at `p = 2`) is an eigenvalue of `(bipartiteCycleJoinGraph 2 3).distanceMatrix ℝ`, whereas the eigenvalues listed in Theorem 2.8 at `p = 2, n = 3` are `-2` (twice), `-1` (twice), and `3 ± √13`.
- **Amended formalization**: `Papers.arxiv_2603_07232.charpoly_distanceMatrix_bipartiteCycleJoinGraph` in [`BipartiteCycleSpectra.lean`](Papers/arxiv_2603_07232/BipartiteCycleSpectra.lean) includes the linear factor `(X - C (p - 2))`.

### 3. Section 2, Theorem 2.9: Two Omitted `D`-Integral Graphs `K_{2,2} \nabla C_4` and `K_{9,9} \nabla C_4`

- **Source location**: `main_after_referee.tex`, lines 212–229 (Theorem 2.9; Case 2).
- **Note**: Theorem 2.9 states that `K_{p,p} \nabla C_n` is `D`-integral iff `(p, n) = (1, 3)` or `(4, 6)`. In Case 2 (`n = 4`), solving the quadratic `9p^2 - 4p + (36 - c^2) = 0` gives `p = (4 \pm \sqrt{36c^2 - 1280})/18`, but line 222 miscomputes the discriminant as `4c^2 - 1040` and therefore solves `4c^2 - q^2 = 1040` (lines 222–227). The exact equation `36c^2 - q^2 = 1280`, equivalently `(3c - |9p - 2|)(3c + |9p - 2|) = 320`, has factorizations `8 \times 40` and `2 \times 160`, yielding `(c, p) = (8, 2)` and `(c, p) = (27, 9)`.
- **Lean counterexamples**: `Papers.arxiv_2603_07232.counterexample_theorem4_bipartiteCycleJoinGraph_2_4` and `Papers.arxiv_2603_07232.counterexample_theorem4_bipartiteCycleJoinGraph_9_4` in [`DistanceIntegral.lean`](Papers/arxiv_2603_07232/DistanceIntegral.lean), proving `((bipartiteCycleJoinGraph 2 4).distanceMatrix ℝ).HasIntegralSpectrum` and `((bipartiteCycleJoinGraph 9 4).distanceMatrix ℝ).HasIntegralSpectrum`.
- **Amended formalization**: `Papers.arxiv_2603_07232.isDistanceIntegral_bipartiteCycleJoinGraph_iff` in [`DistanceIntegral.lean`](Papers/arxiv_2603_07232/DistanceIntegral.lean) proves `D`-integrality holds iff `(p, n) ∈ {(1, 3), (2, 4), (9, 4), (4, 6)}`.

### 4. Lemma 2.10: Shifted Index Range `k = 2, \dots, n` for Cycle Eigenvalues of `D(\mathbf{DB}(W_{m,n}))`

- **Source location**: `main_after_referee.tex`, lines 233–240 (Lemma 2.10, and repeated at lines 244–249).
- **Note**: The cycle distance eigenvalues `-2 - 2\cos(2k\pi/n)` (multiplicity `2`) are indexed by `k = 2, \dots, n` instead of `k = 1, \dots, n - 1`. At `k = n` this replaces one pair of `-2 - 2\cos(2\pi/n)` eigenvalues by `-2 - 2\cos(2\pi) = -4` with multiplicity `2`.
- **Lean counterexample**: `Papers.arxiv_2603_07232.counterexample_lemma_dumbbell_cycleEigenvalues_2_3` in [`DistanceIntegral.lean`](Papers/arxiv_2603_07232/DistanceIntegral.lean), proving on `\mathbf{DB}(W_{2,3})` (`m = 2 \ge 2`, `n = 3 \ge 3`) that the true multiplicity of `-1` is `5` (rather than `3`) and that of `-4` is `1` (rather than `3`), while the paper's `k = 2, 3` cycle term yields `-1` and `-4`.
- **Amended formalization**: `Papers.arxiv_2603_07232.charpoly_distanceMatrix_dumbbellWheelGraph` in [`DumbbellSpectra.lean`](Papers/arxiv_2603_07232/DumbbellSpectra.lean) takes the product over `k ∈ Finset.Ico 1 n` (`k = 1, \dots, n - 1`).

### 5. Lemma 3.1: Misplaced Multiplicity Exponent `(3m + 5n - 2)^{n - 1}` in `D^L(\mathbf{DB}(W_{m,n}))`

- **Source location**: `main_after_referee.tex`, lines 263–268 (Lemma 3.1).
- **Note**: The cycle eigenvalues of `D^L(\mathbf{DB}(W_{m,n}))` are printed as `\{(3m + 5n - 2)^{n - 1} + 2\cos(2k\pi/n)\}^2` (`k = 1, \dots, n - 1`), placing `n - 1` as an algebraic power on `3m + 5n - 2` rather than as the range of `k`; the actual eigenvalues are `3m + 5n - 2 + 2\cos(2k\pi/n)` (`k = 1, \dots, n - 1`), each with multiplicity `2`.
- **Lean counterexample**: `Papers.arxiv_2603_07232.counterexample_lemma6_dumbbell_cycleEigenvalues_2_3` in [`DistanceLaplacianIntegral.lean`](Papers/arxiv_2603_07232/DistanceLaplacianIntegral.lean), proving that `18` is an eigenvalue of `D^L(\mathbf{DB}(W_{2,3}))` with multiplicity `4`, while `(3 \cdot 2 + 5 \cdot 3 - 2)^{3 - 1} + 2\cos(2\pi/3) = 19^2 - 1 = 360` is not an eigenvalue.
- **Amended formalization**: `Papers.arxiv_2603_07232.charpoly_distLapMatrix_dumbbellWheelGraph` in [`DumbbellSpectra.lean`](Papers/arxiv_2603_07232/DumbbellSpectra.lean) gives the exact characteristic polynomial with factor `∏ k ∈ Finset.Ico 1 n, (X - C (3m + 5n - 2 + 2\cos(2k\pi/n)))^2`.

### 6. Section 3 & Theorem 3.2: Two Omitted `D^L`-Integral Dumbbell Graphs `\mathbf{DB}(W_{4,6})` and `\mathbf{DB}(W_{5,6})`

- **Source location**: `main_after_referee.tex`, line 261 ("8 scattered graphs"), lines 270–287 (Theorem 3.2, listing 9 graphs, Case 3).
- **Note**: Section 3 remarks "8 scattered graphs" before Theorem 3.2 lists 9 graphs, and Case 3 (`n = 6`, `(3m - 18)^2 + 160 = c^2`) solves only `3m - 18 > 0` for factor pairs `10 \times 16` (`3m - 18 = 3`, giving `m = 7`) and `20 \times 8` (`3m - 18 = 6`, giving `m = 8`), overlooking the negative sign `3m - 18 < 0` (`3m - 18 = -3` giving `m = 5` and `3m - 18 = -6` giving `m = 4`). Notice also that both `(4, 6)` and `(5, 6)` satisfy the Section 1 standing assumption `m \ge 2`.
- **Lean counterexamples**: `Papers.arxiv_2603_07232.counterexample_theorem6_dumbbell_4_6` and `Papers.arxiv_2603_07232.counterexample_theorem6_dumbbell_5_6` in [`DistanceLaplacianIntegral.lean`](Papers/arxiv_2603_07232/DistanceLaplacianIntegral.lean), proving `((dumbbellWheelGraph 4 6).distLapMatrix ℝ).HasIntegralSpectrum` and `((dumbbellWheelGraph 5 6).distLapMatrix ℝ).HasIntegralSpectrum`.
- **Amended formalization**: `Papers.arxiv_2603_07232.isDistLapIntegral_dumbbellWheelGraph_iff` in [`DistanceLaplacianIntegral.lean`](Papers/arxiv_2603_07232/DistanceLaplacianIntegral.lean) establishes the complete 11-pair classification `{(4, 3), (5, 3), (5, 4), (6, 4), (14, 4), (4, 6), (5, 6), (7, 6), (8, 6), (12, 6), (19, 6)}`.

## Source & Attribution

- **Title**: *On distance integral and distance Laplacian integral graphs*
- **Author(s)**: S. Pirzada, Ummer Mushtaq, Leonardo de Lima
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2603.07232 (`arXiv:2603.07232v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes Sections 1–3 of `main_after_referee.tex` (`arXiv:2603.07232`) completely on canonical `SimpleGraph` and `Matrix` types, including graph constructions, connectivity, shortest-path distances, vertex transmissions, exact characteristic polynomial factorizations, Diophantine integrality classifications, and compiling counterexamples with amended statements for all statement discrepancies noted in `## Formalization Notes`.

## Module Structure

| Paper Section | Module | Summary |
|:--- |:--- |:--- |
| Sections 1–3 | [`Papers.arxiv_2603_07232.Graphs`](Papers/arxiv_2603_07232/Graphs.lean) | Graph constructions (`W_{m,n}`, `EGW(a,m,n)`, `K_{p,p} \nabla C_n`, `\mathbf{DB}(W_{m,n})`), connectivity, all-pairs `dist`, and `transmission`. |
| Section 2 (Lemmas 2.1–2.5) | [`Papers.arxiv_2603_07232.Spectra`](Papers/arxiv_2603_07232/Spectra.lean) | Cycle adjacency spectrum (repaired Lemma 2.1), equitable partition and shifted block-equitable spectral reductions (Lemmas 2.2, 2.3), trigonometric integrality criteria, and exact `D`-spectra for `W_{m,n}` (Lemma 2.4) and `EGW(a,m,n)` (Lemma 2.5). |
| Section 2 (Theorem 2.8) | [`Papers.arxiv_2603_07232.BipartiteCycleSpectra`](Papers/arxiv_2603_07232/BipartiteCycleSpectra.lean) | Exact characteristic polynomial (repaired Theorem 2.8) and `D`-integrality criterion for `K_{p,p} \nabla C_n`. |
| Sections 2–3 (Lemmas 2.10, 3.1) | [`Papers.arxiv_2603_07232.DumbbellSpectra`](Papers/arxiv_2603_07232/DumbbellSpectra.lean) | Exact `D` and `D^L` characteristic polynomials (repaired Lemmas 2.10 and 3.1) and integrality equivalences for `\mathbf{DB}(W_{m,n})`. |
| Section 2 (Theorems 2.6, 2.7, 2.9, 2.11, Fact 1) | [`Papers.arxiv_2603_07232.DistanceIntegral`](Papers/arxiv_2603_07232/DistanceIntegral.lean) | Distance-integral graph classifications (Theorems 2.6, 2.7, amended Theorem 2.9, Theorem 2.11), Fact 1, and Section 2 counterexamples. |
| Section 3 (Theorem 3.2) | [`Papers.arxiv_2603_07232.DistanceLaplacianIntegral`](Papers/arxiv_2603_07232/DistanceLaplacianIntegral.lean) | Complete 11-graph classification of `D^L`-integral dumbbell graphs (amended Theorem 3.2) and Section 3 counterexamples. |
| Umbrella re-export | [`Papers.arxiv_2603_07232`](Papers/arxiv_2603_07232/) | Publicly re-exports all six paper modules. |

## Formalization Context

Six statements in the compiled preprint contain discrepancies in omitted eigenvalues, index bounds, exponent placement, or omitted Diophantine solutions; each is documented with a compiling Lean counterexample on canonical `SimpleGraph` carriers and a proved sharp statement in `## Formalization Notes`:

1. Lemma 2.1 omits the `k = 0` adjacency eigenvalue `2` of `C_n`.
2. Theorem 2.8 omits the simple distance eigenvalue `p - 2` of `K_{p,p} \nabla C_n`.
3. Theorem 2.9 (Case 2, `n = 4`) omits the two `D`-integral graphs `K_{2,2} \nabla C_4` and `K_{9,9} \nabla C_4` (leaving 4 `D`-integral graphs in this family rather than 2).
4. Lemma 2.10 indexes the cycle distance eigenvalues of `\mathbf{DB}(W_{m,n})` by `k = 2, \dots, n` instead of `k = 1, \dots, n - 1`.
5. Lemma 3.1 places the exponent `n - 1` inside `(3m + 5n - 2)^{n - 1} + 2\cos(2k\pi/n)` instead of `{3m + 5n - 2 + 2\cos(2k\pi/n)}^2`.
6. Section 3 ("8 scattered graphs") and Theorem 3.2 (listing 9 graphs) omit the two `D^L`-integral dumbbell graphs `\mathbf{DB}(W_{4,6})` and `\mathbf{DB}(W_{5,6})` (`3m - 18 < 0` in Case 3), leaving 11 `D^L`-integral dumbbell graphs in total.
