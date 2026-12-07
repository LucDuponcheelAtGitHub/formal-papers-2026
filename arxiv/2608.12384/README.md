# Multi-point variants of the Newton–Raphson–Simpson method arising from organizing a formal zero according to a function $\phi$ (`arXiv:2608.12384v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Mario DeFranco, *Multi-point variants of the Newton-Raphson-Simpson method arising from organizing a formal zero according to a function $\phi$* (`arXiv:2608.12384v1`, `Final_methods.tex`), inside `namespace Papers.arxiv_2608_12384`.

## Scope

All definitions, lemmas, theorems, and remarks in `Final_methods.tex` are formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Formal polynomial & rooted plane tree weights** (`Defs.lean`): `FormalRing K d` (`MvPowerSeries (IndetIdx d) (RatFunc K)` with `a_1 = RatFunc.X` invertible and `a_i = 0` for `i > d`), `formalPoly K d` (Definition 1), `treeWeight K d` on `TauCeti.ReducedPlanarTree` (Definition 2), and leaf-count homogeneity (`coeff_treeWeight_eq_zero_of_numLeaves_ne`).
- **Tree iteration numbers** (`TreeIteration.lean`): classical `iter` (Definition 3), generalized `iterPhi φ` via `maxPhi` and `maxMult` (Definition 4), and uniqueness of `nrsPhi` for `L = 1` (Remark 1).
- **Formal tree series & partial formal zeros** (`FormalSeries.lean`): `treeSeriesSum`, the formal zero `Z = formalZero K d` (Definition 2), unconditional `HasSum` summability in `MvPowerSeries.WithPiTopology`, unit invertibility of `f'(z)` when `constantCoeff z = 0`, the vanishing identity `f(Z) = 0` (`formalPoly_eval_formalZero`), and partial formal zeros `Z_N = partialFormalZero K φ d N` (Definition 5).
- **Combinatorial recurrences** (`Recurrence.lean`): Lemma 1 (`partialFormalZero_krsum`, `hasSum_partialFormalZero_krsum`) and Lemma 2 (`partialFormalZero_krsum_bounded`, `partialFormalZero_krsum_of_range_eq`).
- **Main theorem & Newton–Raphson–Simpson specialization** (`MainTheorem.lean`): Theorem 1 / Equation (5) in Hasse-derivative form over arbitrary fields (`partialFormalZero_main_hasse`) and in factorial form over characteristic-zero fields (`partialFormalZero_main_charZero`, `partialFormalZero_main_of_range_eq`), plus the Section 1 Newton–Raphson–Simpson recurrence for `L = 1` (`partialFormalZero_nrs_recurrence`).
- **The max-phi iterative method & Remark 1** (`MaxPhiMethod.lean`): Definition 6 (`maxPhiStep`, `maxPhiIter`, `maxPhiIter_pos`, and `partialFormalZero_eq_formalPolyMaxPhiStep`), Taylor polynomial representation (`taylorApprox`, `sum_phiPreimage_eq_taylorApprox_sub`, `sum_phiPreimage_eq_taylorWithinEval_sub`), and the `L = 1` reduction to Newton–Raphson–Simpson (`maxPhiIter_eq_nrs_of_L_eq_one`, `maxPhiIter_eq_scalarNewtonIter_of_L_eq_one`).

## Module Map

| File | Content |
|:--- |:--- |
| `Papers/arxiv_2608_12384.lean` | Root umbrella importing all submodules |
| `Papers/arxiv_2608_12384/Defs.lean` | Indeterminate coefficients `a_i`, formal polynomial `f(z)` (Definition 1), rooted plane tree weights `w(T)` (Definition 2) |
| `Papers/arxiv_2608_12384/TreeIteration.lean` | Classical `iter(T)` (Definition 3), generalized `iter_φ(T)`, `max_φ(T)`, `maxMult_φ(T)` (Definition 4), `L = 1` uniqueness (Remark 1) |
| `Papers/arxiv_2608_12384/FormalSeries.lean` | Formal tree sums `treeSeriesSum`, formal zero `Z` (Definition 2), `f'(z)` invertibility, `f(Z) = 0`, `Z_N` (Definition 5) |
| `Papers/arxiv_2608_12384/Recurrence.lean` | Lemma 1 and Lemma 2 |
| `Papers/arxiv_2608_12384/MainTheorem.lean` | Theorem 1 (Equation (5)) and Section 1 NRS recurrence |
| `Papers/arxiv_2608_12384/MaxPhiMethod.lean` | Definition 6, Remark 1 (Taylor approximation & `L = 1` NRS reduction) |
| `## Formalization Notes` | Formalization notes log (`None.`) |

## Formalization Notes

Source: `Final_methods.tex` (`arXiv:2608.12384v1`, Mario DeFranco, *Multi-point variants of the Newton-Raphson-Simpson method arising from organizing a formal zero according to a function $\phi$*).

None.

## Source & Attribution

- **Title**: *Multi-point variants of the Newton-Raphson-Simpson method arising from organizing a formal zero according to a function $\phi$*
- **Author(s)**: Mario DeFranco
- **Copyright**: Copyright © 2026 Mario DeFranco (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.12384 (`arXiv:2608.12384v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
