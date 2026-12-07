# Impossibility of a Nontrivial Brunn--Minkowski Inequality for Higher Dirichlet Eigenvalues (`arXiv:2607.04418`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

No mathematical discrepancies or missing hypotheses were identified between `LN_2026_NoBM.tex` (`arXiv:2607.04418`, dated `2026-07-05` in `SOURCE_LICENSE.txt`) and the Lean 4 formalization.

Note on source metadata: the staged source directory contains `LN_2026_NoBM.tex` and `SOURCE_LICENSE.txt` without an `arxiv_metadata.json` manifest; `SOURCE_LICENSE.txt` spells the title with singular `eigenvalue`, while `LN_2026_NoBM.tex` uses plural `eigenvalues`. Both forms are documented in `README.md`.

## Source & Attribution

- **Title**: *Impossibility of a nontrivial Brunn--Minkowski inequality for higher Dirichlet eigenvalue* (compiled TeX title: *Impossibility of a nontrivial Brunn--Minkowski inequality for higher Dirichlet eigenvalues*)
- **Author(s)**: Trí Minh Lê, Khai-Hoan Nguyen-Dang
- **Copyright**: Copyright © 2026 Trí Minh Lê, Khai-Hoan Nguyen-Dang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04418 (`arXiv:2607.04418v1`; staged from `LN_2026_NoBM.tex` without `arxiv_metadata.json`, dated `2026-07-05` in `SOURCE_LICENSE.txt`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all compiled definitions, facts, lemmas, propositions, claims, remarks, and the main theorem of `LN_2026_NoBM.tex`:

- **Unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)**:
  - `fact_eigOnBox`, `dirichletVariationalEigenvalue_rectBox_eq_of_monotone`, and `fact_eigHo` (box eigenvalue enumeration and `-2`-homogeneity on convex bodies);
  - `lem_continuity` (continuity of `(x, y) ↦ λ_j([0, x] × [0, y])` on `(0, ∞)²` for `j ≥ 1`);
  - `lem_2D_wierdBox_pos`, `lem_2D_wierdBox_neg`, `claim_eigOnProduct`, `claim_eigOnProduct_closedBox`, `prop_wierdBox_rectBox`, and `prop_wierdBox` (rectangular midpoint eigenvalue-ratio perturbations in dimension `N ≥ 2` for `j ≥ 2`);
  - **`thm_noBM`** (Theorem `thm.noBM`: for `j ≥ 2` and `N ≥ 2`, Minkowski concavity of `f ∘ λ_j` on convex bodies in `ℝ^N` forces `f` to be constant on `(0, ∞)`);
  - **`prop_BM1`** (`prop_BM1_mp` and `prop_BM1_mpr`, Proposition `prop.BM1`: for `N ≥ 2`, Minkowski concavity of `f ∘ λ_1` on convex bodies in `ℝ^N` holds if and only if `r ↦ f(r⁻²)` is concave and nondecreasing on `(0, ∞)`, using the unconditional PaperLib proof of Brascamp--Lieb Minkowski concavity `Spectral.brascampLieb_firstDirichletEigenvalue` via `Spectral.concave_comp_firstDirichletEigenvalue`);
  - `remark_dimOne_counterexample` (necessity of `N ≥ 2` in Proposition `prop.BM1`: in `N = 1`, `f(r) = -r^(-1/2)` gives `g(r) = -r`, concave and strictly decreasing, while `f ∘ λ_1` is affine on all 1D convex bodies);
  - `thm_noBM_nonvacuous` and `prop_BM1_nonvacuous` (joint satisfiability checks).

## Module Map

- `Papers/arxiv_2607_04418/BoxContinuity.lean`: rectangular coordinate boxes `rectBox`, mode eigenvalues `rectModeEigenvalue`, box eigenvalue enumeration (`fact_eigOnBox`), dilation homogeneity (`fact_eigHo`), and planar eigenvalue continuity (`lem_continuity`).
- `Papers/arxiv_2607_04418/RectangularPerturbation.lean`: 2D positive/negative midpoint eigenvalue-ratio perturbations (`lem_2D_wierdBox_pos`, `lem_2D_wierdBox_neg`), product-box spectral separation (`claim_eigOnProduct`, `claim_eigOnProduct_closedBox`), and `N`-dimensional rectangular realization (`prop_wierdBox_rectBox`, `prop_wierdBox`).
- `Papers/arxiv_2607_04418/NoBrunnMinkowski.lean`: main impossibility theorem (`thm_noBM`), characterization for `λ_1` (`prop_BM1_mp`, `prop_BM1_mpr`, `prop_BM1`), 1D necessity remark (`remark_dimOne_counterexample`), and non-vacuity checks (`thm_noBM_nonvacuous`, `prop_BM1_nonvacuous`).
- `Papers/arxiv_2607_04418.lean`: umbrella re-export module.
