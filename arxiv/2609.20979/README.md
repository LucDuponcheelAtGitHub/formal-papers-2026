# An elementary proof of the Komlós conjecture (`arXiv:2609.20979`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sankeerth Rao Karingula and Shachar Lovett, *"An elementary proof of
the Komlós conjecture"* (`arXiv:2609.20979`, staged source
`komlos.tex`).

## Formalization Notes

Source: Sankeerth Rao Karingula and Shachar Lovett, *"An elementary proof of the Komlós
conjecture"*, `arXiv:2609.20979` (`komlos.tex`; `SOURCE_LICENSE.txt`
dated `2026-09-22` omits an explicit `vN` version suffix and `komlos.tex` includes the paper's
post-posting updates in *"Subsequent developments"*).

None.

## Source & Attribution

- **Title**: *An elementary proof of the Komlós conjecture*
- **Author(s)**: Sankeerth Rao Karingula, Shachar Lovett
- **Copyright**: Copyright © 2026 Sankeerth Rao Karingula, Shachar Lovett (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20979v2 (`arXiv:2609.20979v2`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every definition, lemma, and theorem is proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axiomatized theorems, and zero conjectural hypotheses.
- **Namespace isolation**: All formalization declarations live inside `namespace Papers.arxiv_2609_20979`.
- **Canonical carriers**: Built directly over `EuclideanSpace ℝ (Fin d)` (including `EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp`), `EuclideanSpace.snocCoords` and `EuclideanSpace.snocCoordsLinearEquiv` (`PaperLib.Analysis.QuantitativeRectifiability.Basic`), finitely supported probability distributions `Finsupp.IsProbMeasure` / `Finsupp.l1Norm` / `Finsupp.mass` (`PaperLib.Probability.ProbabilityMassFunction.FinitelySupported`), and discrepancy predicates `Discrepancy.IsSignVector` / `Discrepancy.IsKomlosSeq` / `Discrepancy.HasDiscrepancyAtMost` (`PaperLib.Combinatorics.Discrepancy.Basic`).
- **Source coverage**: Formalizes every mathematical definition, claim, lemma, theorem, and the Komlós conjecture statement in `komlos.tex` (Sections 1, 3, and 4). Informal literature survey paragraphs ("Progress toward the conjecture", "Prefix discrepancy", "Related work", "Subsequent developments") are expository background and contain no standalone numbered claims of this paper.

## Module Map

| Module | Source section / role | Main Lean declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2609_20979`](Papers/arxiv_2609_20979/) | Umbrella re-export | Re-exports all five modules below |
| [`ShiftDistance`](Papers/arxiv_2609_20979/ShiftDistance.lean) | Section 1 Notation & Definition `def:shift-distance` | `eventProb`, `mean`, `mean_mem_convexHull_support`, `mem_convexHull_iff_exists_isProbMeasure`, `statDist`, `translate`, `shiftDist`, `sum_min_translate_eq_one_sub_shiftDist` |
| [`Balancing`](Papers/arxiv_2609_20979/Balancing.lean) | Section 3 (`sec:balancing`), `def:splitting`, `claim:shift-contraction`, `lemma:balancing` | `splitProd`, `splitEuclidean`, `mean_splitProd`, `mean_splitEuclidean`, `shiftDist_splitProd_le`, `shiftDist_splitEuclidean_snocCoords_le`, `exists_signVector_mean_add_mem_convexHull_support`, `exists_signVector_mean_add_mem_convexHull_support_euclidean` |
| [`ContinuousCube`](Papers/arxiv_2609_20979/ContinuousCube.lean) | Section 4 (`sec:cube`), `lemma:continuous-cube`, `eq:directional-energy`, `eq:continuous-shift` | `cubeSet`, `tentRoot`, `cubeTentRoot`, `cubeDensity`, `integral_tentRoot_sq`, `integral_deriv_tentRoot_sq`, `integral_tentRoot_mul_deriv_tentRoot`, `integral_fderiv_cubeTentRoot_sq`, `half_integral_abs_cubeDensity_shift_sub_le`, `exists_continuous_cube_density` |
| [`CubeRounding`](Papers/arxiv_2609_20979/CubeRounding.lean) | Section 4 discretization & `lemma:cube` | `gridPoint`, `gridCell`, `shiftedGridCell`, `gridBox`, `roundedCubeDist`, `isProbMeasure_roundedCubeDist`, `mean_roundedCubeDist`, `shiftDist_roundedCubeDist_gridPoint_le`, `exists_cube_probMeasure` |
| [`KomlosTheorem`](Papers/arxiv_2609_20979/KomlosTheorem.lean) | Section 1 Komlós conjecture & `thm:komlos` | `komlos_rat`, `komlos_rat_coord`, `komlos_euclidean`, `komlos_euclidean_coord`, `komlos_seq_hasDiscrepancyAtMost`, `komlos_conjecture_proved`, `komlos_conjecture_seq` |

## Main Results & Non-Vacuity Witnesses

- **Komlós theorem (`thm:komlos`)**: `komlos_euclidean` (and `komlos_euclidean_coord`, `komlos_rat`, `komlos_seq_hasDiscrepancyAtMost`) proves that any vectors $v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_i\|_2 \le 1$ admit signs $\varepsilon_1, \dots, \varepsilon_n \in \{-1, 1\}$ with $\|\sum_{i=1}^n \varepsilon_i v_i\|_\infty \le 36$.
- **Komlós conjecture**: `komlos_conjecture_proved` and `komlos_conjecture_seq` establish the full universal bound $C = 36 > 0$ for all positive integers $n, d$.
- **Intended-domain non-vacuity and sharpness**:
  - `exists_probMeasure_euclideanSpace_shiftDist_half_and_one` constructs a two-point distribution in $\mathbb{R}^2$ achieving $\Delta(P, u) = \frac{1}{2}$ and $\Delta(P, 2u) = 1$.
  - `exists_balancing_witness_euclideanSpace_fin_one` and `exists_not_mem_convexHull_without_shiftDist_bound` demonstrate joint satisfiability and sharpness of the $\Delta(P, 6v_i) \le \frac{1}{3}$ balancing condition.
  - `cubeTentRoot_zero_fin3`, `cubeDensity_zero_fin3`, `half_integral_abs_cubeDensity_shift_single_fin3_bounds`, and `exists_cube_probMeasure_pythagorean_fin2` evaluate the continuous and discretized cube densities on concrete $\mathbb{R}^3$ and non-axis-aligned Pythagorean rational vectors in $\mathbb{R}^2$.
  - `exists_komlos_irrational_fin2`, `exists_isKomlosSeq_not_isBeckFialaSeq_hasDiscrepancyAtMost_36`, and `exists_not_komlos_bound_without_norm_le_one` verify non-vacuity on irrational orthonormal vectors, strict Komlós-but-not-Beck–Fiala sequences, and failure without $\|v_i\|_2 \le 1$.
