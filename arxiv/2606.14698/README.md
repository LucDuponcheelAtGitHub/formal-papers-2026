# Formalization of `arXiv:2606.14698v1`: *Resolving the Edge of a Quantum Pyramid*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All pyramid-specific results in the source archive (`arXiv:2606.14698v1`) compile cleanly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream arguments in Section 3 only invoke the continuous-at-`0`, $k = 2$ regime ($k \neq 1$, $a_i > 0$, $x_i > 0$) where the cited equal-variables theorem holds cleanly. However, the general textbook summary of Cîrtoaje's Equal Variables Theorem (Theorem 9, `flat.tex:100–112`) and Proposition 10 (`flat.tex:113–118`) in `arXiv:2606.14698v1` contains three statement discrepancies (all verified and repaired in `Papers/arxiv_2606_14698/FlatEqualVariables.lean` and `PaperLib/Analysis/Real/EqualVariables.lean` without affecting any downstream proof):

1. **Omitted $k \neq 1$ hypothesis (`flat.tex:103`)**:
   - **Location**: `flat.tex:103` (`arXiv:2606.14698v1`).
   - **Issue**: Theorem 9 takes $k \in \mathbb{R}$ while forming $g(x) = f'(x^{1/(k-1)})$, which has a zero denominator at $k = 1$ (and for $k = 1$, the two power constraints $\sum x_j = \sum a_j$ and $\sum x_j^1 = \sum a_j^1$ collapse to a single hyperplane where the extremizer families do not hold).
   - **Resolution**: `Papers.arxiv_2606_14698.eqv_neg`, `eqv_zero`, `eqv_pos_atBot`, `eqv_pos_continuous_max`, and `eqv_pos_continuous_min` separate $k < 0$, $k = 0$, and $k > 0$ with explicit `k ≠ 1` in the $k > 0$ branches.

2. **Domain positivity when $k < 0$ or $\lim_{t \to 0^+} f(t) = -\infty$ (`flat.tex:101, 107–108`)**:
   - **Location**: `flat.tex:101, 107–108` (`arXiv:2606.14698v1`).
   - **Issue**: Theorem 9 states $a_i \ge 0$ and $0 \le x_1 \le \dots \le x_d$ while taking $f : (0, \infty) \to \mathbb{R}$. In Part 1 ($k < 0$), $0^k$ is singular at $0$, so strict positivity $a_i > 0$ and $x_i > 0$ is needed. In Part 2 ($\lim_{t \to 0^+} f(t) = -\infty$), $f(0)$ is undefined on $(0, \infty)$: in the extended reals a zero coordinate sends $S_d$ to $-\infty$ and cannot maximize it, whereas in a total real-valued encoding `f : ℝ → ℝ` assigning a finite value such as $f(0) = 0$, permitting boundary zeros ($d = 3$, $k = 2$, $a = (0, 1, 1)$, $f(t) = -t^{-1}$ on $(0, \infty)$) would allow $a$ to strictly beat every feasible point with $x_0 = x_1$.
   - **Resolution**: `Papers.arxiv_2606_14698.eqv_neg` and `Papers.arxiv_2606_14698.eqv_pos_atBot` state Parts 1 and 2 on the positive domain $0 < a_i$ and $0 < x_i$; `Papers.arxiv_2606_14698.eqv_pos_atBot_zero_boundary_counterexample` records the total-function boundary-zero obstruction on $[0, \infty)^3$ (under standard Lean axioms).

3. **Unsatisfiable $\lim_{t \to 0^+} f(t) = +\infty$ hypothesis in Part 3 (`flat.tex:109`)**:
   - **Location**: `flat.tex:109` (`arXiv:2606.14698v1`).
   - **Issue**: Part 3 of Theorem 9 assumes $k > 0$, $\lim_{t \to 0^+} f(t) = +\infty$, and $u \mapsto f'(u^{1/(k-1)})$ strictly convex on $(0, \infty)$. Under strict convexity (indeed convexity) of $u \mapsto f'(u^{1/(k-1)})$ on $(0, \infty)$ with $k > 0, k \neq 1$, $f'$ is bounded below by an integrable lower bound near $0^+$ (a constant when $k > 1$, and an affine function of $t^{k-1}$ when $0 < k < 1$), which forces $f$ to be bounded above on $(0, 1]$ and contradicts $\lim_{t \to 0^+} f(t) = +\infty$ (which holds only for *strictly concave* $g$, e.g. $f(t) = t^{-1}$, where $-\sum f$ is instead minimized/maximized by the dual case).
   - **Resolution**: Proved unsatisfiable in `Papers.arxiv_2606_14698.eqv_pos_tendsto_atTop_unsatisfiable` (under standard Lean axioms); the mathematically valid Part 3 arises under the continuity-at-`0` waiver (`flat.tex:111`), formalized in `Papers.arxiv_2606_14698.eqv_pos_continuous_min`.

## Source & Attribution

- **Title**: *Resolving the Edge of a Quantum Pyramid*
- **Author(s)**: Alvan Arulandu
- **Copyright**: Copyright © 2026 Alvan Arulandu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.14698 (`arXiv:2606.14698v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries in the compiled TeX of `arXiv:2606.14698v1` (`main.tex`, `obtuse.tex`, `flat.tex`, `obtuse-x.tex`, `flat-x.tex`), built strictly on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℂ (Fin m)`, `EuclideanSpace ℝ (Fin m)`, `Matrix.IsDensityMatrix`, `Matrix.IsFinitePOVM`, and `Matrix.accessibleInfoLog2`). Every theorem is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or open-conjecture hypotheses.

See `## Formalization Notes` for statement adjustments in the cited equal-variables summary (Theorem 9 and Proposition 10 at `flat.tex:100–118`), together with their repaired formulations (`FlatEqualVariables.lean`) and supporting witnesses (`eqv_pos_tendsto_atTop_unsatisfiable`, `eqv_pos_atBot_zero_boundary_counterexample`). All downstream results in Section 3 use only the valid continuous-at-`0`, $k = 2$ case.

## Module Map

### Supporting General Infrastructure (`PaperLib`)

- `PaperLib.Analysis.Real.MeanComparison`: Leach–Sholander extended logarithmic mean inequalities and level-set quadratic comparison.
- `PaperLib.Analysis.Real.EqualVariables`: Cîrtoaje's Equal Variables Theorem and equality uniqueness characterization.
- `PaperLib.InformationTheory.QuantumEntropy.AccessibleInformation`: finite-dimensional POVMs (`Matrix.IsFinitePOVM`), classical–quantum mutual information in nats and bits (`Matrix.ensembleMutualInfoLog2`), accessible information (`Matrix.accessibleInfoLog2`), and rank-one spectral refinement (`Matrix.accessibleInfoLog2_le_of_rankOne_bound`).

### Paper Modules (`Papers.arxiv_2606_14698`)

1. `RolleCounting.lean`: scalar $x^p$ subadditivity (`fact:xp-subadd`), $\ell^p$ norm monotonicity (`fact:lp-monotonicity`), Rolle's theorem (`lemma:rolle`), and root-counting / sign-change tools.
2. `CutoffDimension.lean`: flat $\ell^{2\alpha}$ asymmetric branch, cutoff dimension $d(\alpha)$, and cutoff localization $d(\alpha) \in (6, 7)$ for $\alpha \to 1^-$.
3. `ObtuseReciprocal.lean`: Appendix A.1 algebraic reciprocal inequality for branches of $t \mapsto t e^{-t}$ (`lemma:obtuse-reciprocal`).
4. `FlatBranchBounds.lean`: Appendix A.2 scalar optimization bounds (`lemma:m2-right-min`, `lemma:m2-left-min`, `lemma:m1-min`).
5. `Defs.lean`: quantum pyramid states (`pyramidStateR`, `pyramidStateAB`), Table 1 regime predicates, POVM families (`acutePOVM`, `obtusePOVM`, `flatPairDiffPOVM`), complex-to-real reduction (`lemma:C-to-R`), and sphere/zero-sum Lagrange multiplier lemmas (`lemma:obtuse-lagrange`, `lemma:flat-lagrange`).
6. `AcuteEntropy.lean`: Theorem 1 (`thm:acute-ineq`) acute complex-sphere entropy inequality and equality characterization.
7. `ObtuseMinimizers.lean`: zero-coordinate characterization (`lemma:obtuse-zero`), at-most-three-values bound (`lemma:obtuse-three`), local minimizer shape (`lemma:obtuse-shape`, `lemma:obtuse-shape-final`), and elimination of three-value minimizers (`lemma:obtuse-no-three`).
8. `ObtuseMain.lean`: two-value reduction (`lemma:obtuse-two`), threshold root $\tau_o(m)$ and probability $p(m)$, and Theorem 3 (`thm:obtuse-59-67`, eqs. 59 and 67 with full equality cases).
9. `FlatEqualVariables.lean`: repaired Equal Variables Theorem (Theorem 9) and extremizer uniqueness (Proposition 10), domain/hypothesis witnesses (`eqv_pos_tendsto_atTop_unsatisfiable`, `eqv_pos_atBot_zero_boundary_counterexample`), and joint witnesses (`eqv_repaired_witnesses`).
10. `FlatMinimizers.lean`: zero-sum reduction (`lemma:alpha<=1/2`, `lemma:d<=2`, `lemma:flat-zero`, `lemma:3v-fam`) and full equal-variables reduction (`flat_k2_eq_one`, `lemma:k2=1`, plus nonzero $d \ge 3$ refinement `flat_k2_eq_one_of_no_zero`).
11. `FlatMain.lean`: $k_2 = 1$ case bounds (`lemma:a1/2_k0>=2`, `lemma:alpha1/2_k0=1`, `lemma:alpha>1_k2=1_k0>=2`, `lemma:alpha>1_k2=1_k0=1`), Theorem 6 (`thm:flat-main`, including full equality cases and the $(d,\alpha)=(3,2)$ constant identity), Proposition 7, and Theorem 5 (`thm:flat-ineq`).
12. `PyramidDuality.lean`: Table 1 degenerate `ort`/`orthogonal`/`flat(m=2)` regimes, average-state spectral decomposition and SRM identity, pure-state duality, and acute Corollary 2 (`eq:acute-M`).
13. `ObtuseInfo.lean`: obtuse $(r_0, p)$ parameterization (`obtusePFromR0`), Corollary 4 (`corr:obtuse-info`), $m = 3$ threshold localization $p(3) \in (49/57, 361/411)$, and the lifted trine witness (`lifted_trine_witness`).
14. `AccessibleInfo.lean`: Gram-matrix SRM identity (`srm_gram_formula_pyramid`), Corollary 8 (`flat_pyramid_accessibleInfoLog2` plus $t \to \infty$ POVM and mutual-information limits), Table 1 unified summary (`table1_pyramid_summary`), and joint non-vacuity across all regimes (`joint_nonvacuity_witnesses`).

## Building

```bash
lake build
```
