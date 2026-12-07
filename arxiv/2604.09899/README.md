# Formalization of *"The attainable almost sure large dimensions"* (`arXiv:2604.09899v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record the compiled mathematical statement discrepancies identified while formalizing
Kathryn E. Hare and Franklin Mendivil, *"The attainable almost sure large dimensions"*
(`arXiv:2604.09899v1`, source file `RangeLargeDimFunc_arxiv.tex`), together with Lean 4
counterexample witnesses under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

### 1. Definition 1 Doubling Axiom vs. Proposition 2(iv)

- **Compiled location (`arXiv:2604.09899v1`)**: Definition 1 (lines 189–193)
  and Proposition 2(iv) (line 313).
- **Note**: Definition 1 requires every dimension function $\Phi : (0, 1) \to \mathbb{R}^+$
  to satisfy the doubling bound $(2t)^{1 + \Phi(2t)} \le C \, t^{1 + \Phi(t)}$ for all
  $0 < t < T$. Iterating this bound along $t_n = t_0 / 2^n$ shows that for any $k \in \mathbb{N}$
  with $C < 2^{1+k}$, $\Phi(t_n)$ cannot remain bounded below by $k$ for all sufficiently small
  $t_n > 0$. Consequently, no function $\Phi$ satisfying the doubling condition in Definition 1 can
  also satisfy $\lim_{t \to 0^+} \Phi(t) = \infty$ as hypothesized in Proposition 2(iv).
- **Lean witness (`Papers/arxiv-2604.09899/DimensionProperties.lean`)**:
  - `Papers.arxiv_2604_09899.errata_prop2_iv_doubling_vacuous`: proves
    `∀ (Φ : ℝ → ℝ), IsDimFunction Φ → ¬ Tendsto Φ (𝓝[>] 0) atTop`.
  - Repair (`prop2_iv_set`, `prop2_iv_measure`): Proposition 2(iv) holds without assuming the
    doubling axiom (alongside total boundedness of the set or measure support on general pseudometric
    spaces, which holds automatically for bounded subsets of Euclidean space), witnessed non-vacuously
    by $\Phi(t) = |\log t|$ on $[0, 1]$ and $\mathrm{vol}|_{[0,1]}$ in
    `prop2_iv_absLog_witness_Icc`.

### 2. Midpoint Tie Index in Lemma 27 and Algorithm Case 2 when $\alpha_N = \beta_N$

- **Compiled location (`arXiv:2604.09899v1`)**: Lemma 27 (lines 1791–1806) and Section 6.3, Case 2
  (lines 1932–1947).
- **Note**: In the paper's 1-indexed notation ($N$ chosen so that
  $\beta_N - \alpha_N \ge 0 > \beta_{N+1} - \alpha_{N+1}$), when $\alpha_N = \beta_N$, the
  weighted exponent sums satisfy $T_{N-1} = T_N < T_{N+1}$ (since
  $T_N = T_{N-1} + (\alpha_N - \beta_N)\pi_N = T_{N-1}$ while
  $T_{N+1} = T_N + (\alpha_{N+1} - \beta_{N+1})\pi_{N+1} > T_N$). Therefore, at $p = 1/2$,
  $$M(1/2) = f_{N-1}(1/2) = f_N(1/2) > f_{N+1}(1/2),$$
  and the two tied maximal functions at $p = 1/2$ are $f_{N-1}$ and $f_N$ (with $f_N$ dominating
  $f_{N-1}$ on $(1/2 - \varepsilon, 1/2)$ and $f_{N-1}$ dominating $f_N$ on
  $(1/2, 1/2 + \varepsilon)$), rather than $f_N$ and $f_{N+1}$. In the paper's text, Lemma 27 and
  Case 2 inadvertently write $f_N(1/2) = f_{N+1}(1/2)$ and trace $f_{N+1}$ on
  $(1/2 - \varepsilon, 1/2)$.
- **Lean witness (`Papers/arxiv-2604.09899/TwoSimilarities/Algorithm.lean`)**:
  - `Papers.arxiv_2604_09899.TwoSimilarities.errata_lemma_half_counterexample`: exhibits the
    valid `TwoSimConfig` with $L = 3, N = 2, a = 1/2$, $\alpha = (1, 2, 3)$, $\beta = (3, 2, 1)$,
    $\pi = (1/3, 1/3, 1/3)$ (where in 0-based Lean indexing, indices $0, 1, 2$ correspond to
    1-based IFSs $1, 2, 3$, so $\alpha_2 = \beta_2 = 2$ is index `1`), proving
    $f_3(1/2) < f_2(1/2)$ and $f_1(1/2) = f_2(1/2)$.
  - Repair (`TwoSimConfig.M_half_tie_of_eq`, `TwoSimConfig.minAlgorithm`): uses the adjacent pair
    `f_{N-1}` and `f_N` (in 0-based `Fin (L + 1)` indexing), recovering the full finite algorithm
    correctness theorem `TwoSimConfig.minAlgorithm_spec`.

### 3. Non-Strict Inequality $p_0 \ge 1/2$ in Proposition 29(ii) when $\beta_2 = \alpha_2$

- **Compiled location (`arXiv:2604.09899v1`)**: Section 6.4, Proposition 29(ii) (lines 1975–1979).
- **Note**: Proposition 29(ii) assumes $\beta_1 - \alpha_1 > \beta_2 - \alpha_2 \ge 0$
  (in 1-based indexing) and states $p_0 = 1 / (1 + a^{(\beta_2 - \alpha_2)\theta_0}) > 1/2$.
  When $\beta_2 = \alpha_2$, the exponent $(\beta_2 - \alpha_2)\theta_0$ vanishes, so $p_0 = 1/2$
  rather than $p_0 > 1/2$.
- **Lean witness (`Papers/arxiv-2604.09899/TwoSimilarities/Examples.lean`)**:
  - `Papers.arxiv_2604_09899.TwoSimilarities.errata_twoIFS_p0_eq_half`: instantiates
    Proposition 29(ii) with $L = 2, a = 1/2$, $\alpha = (1, 2)$, $\beta = (3, 2)$,
    $\pi = (1/2, 1/2)$, verifying that $p = 1/2$ is the unique global minimizer of $M$ on $(0, 1)$.
  - Repair (`twoIFS_case_ii`): proves the exact equivalence `1 / 2 < p₀ ↔ 0 < β₁ - α₁` (0-based
    indexing for the second IFS), separating $p_0 > 1/2$ ($\beta_2 > \alpha_2$) from
    $p_0 = 1/2$ ($\beta_2 = \alpha_2$).

## Source & Attribution

- **Title**: *The attainable almost sure large dimensions*
- **Author(s)**: Kathryn E. Hare, Franklin Mendivil
- **Copyright**: Copyright © 2026 Kathryn E. Hare, Franklin Mendivil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09899 (`arXiv:2604.09899`, formalized version:
  `arXiv:2604.09899v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, lemmas, theorems, corollaries, concrete
examples (including the Figure 1 model specifications), and mathematical remarks from
`arXiv:2604.09899v1` (`RangeLargeDimFunc_arxiv.tex`), strictly inside
`namespace Papers.arxiv_2604_09899`, on top of canonical metric $\Phi$-dimension carriers in
`PaperLib.Topology.MetricSpace.PhiDimension`.

All declarations across `Papers.arxiv_2604_09899` and the supporting
`PaperLib.Topology.MetricSpace.PhiDimension` modules are proved cleanly with zero `sorry` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three compiled statement discrepancies in `arXiv:2604.09899v1` are documented with compiling
counterexamples and amended formulations in `## Formalization Notes`:
1. Definition 1's doubling axiom is incompatible with $\Phi(t) \to \infty$ as $t \to 0^+$ in
   Proposition 2(iv) (dropped in `prop2_iv_set` and `prop2_iv_measure`).
2. In Lemma 27 and Section 6.3 Case 2 when $\alpha_N = \beta_N$, the tied maximal curves at
   $p = 1/2$ are $f_{N-1}$ and $f_N$ rather than $f_N$ and $f_{N+1}$.
3. In Proposition 29(ii), the strict inequality $p_0 > 1/2$ holds iff $\beta_2 > \alpha_2$, with
   $p_0 = 1/2$ when $\beta_2 = \alpha_2$.

In Section 6, when lifting `TwoSimConfig` results from the combinatorial envelope $M(p)$ and
$G_p(\theta)$ to actual random Moran measures (`moranMeasure`), strong separation
(`TwoSimConfig.IsStronglySeparated`: $a^{\alpha_i} + a^{\beta_i} < 1$ for all $i$) is included as
an explicit hypothesis matching Section 3's separation requirement on `MoranIFSFamily`.

## Module Map

### Supporting Library Modules (`PaperLib.Topology.MetricSpace.PhiDimension`)

- `PaperLib/Topology/MetricSpace/PhiDimension/Basic.lean`: open-ball covering numbers,
  `IsDimFunction`, `IsLargeDimFunction`, `IsSmallDimFunction`, `upperPhiDimSet`,
  `lowerPhiDimSet`, `quasiLowerDimSet`, `upperPhiDimMeasure`, `lowerPhiDimMeasure`,
  `IsSupportDoubling`, `quasiAssouadDimMeasure`, `quasiLowerDimMeasure`, `upperAssouadDimMeasure`,
  and `lowerAssouadDimMeasure`.
- `PaperLib/Topology/MetricSpace/PhiDimension/Properties.lean`: monotonicity in $\Phi$, set and
  measure dimension hierarchies, quasi-Assouad comparisons, and upper box-dimension limits.
- `PaperLib/Topology/MetricSpace/PhiDimension/MeasureHausdorffMinkowski.lean`: Hausdorff and
  upper Minkowski dimensions of measures and comparison/limit theorems with $\Phi$-dimensions.

### Paper Modules (`Papers/arxiv-2604.09899/`)

- `Papers/arxiv-2604.09899.lean`: top-level umbrella re-exporting all paper modules.
- `Papers/arxiv-2604.09899/DimensionProperties.lean`: Section 2 propositions (`Proposition 1`,
  `Proposition 2(i)–(iv)`), the $C \cup [2, 3]$ lower-dimension counterexample, the $|\log t|$
  non-vacuity witness, and the doubling-condition formalization note witness.
- `Papers/arxiv-2604.09899/Model.lean`: Section 3 random Moran IFS model (`UnitSimilarity`,
  `MoranIFSFamily`, `RandomMoranModel`), random Moran sets `moranSet`, random measures
  `moranMeasure`, support and doubling properties, and the Hausdorff dimension parameter
  `hausdorffDimParam` ($D$).
- `Papers/arxiv-2604.09899/GFunctions.lean`: Section 3 extremal index selectors `maxIndex` and
  `minIndex`, `Gfunc`, `GprimeFunc`, `Hfunc`, `supG`, `infGprime`, fixed-point characterizations,
  finite-alphabet continuity, and comparison with $D$.
- `Papers/arxiv-2604.09899/AsymptoticBridge.lean`: deterministic cylinder-to-ball covering bridges
  and strong-law reductions relating `moranMeasure` $\Phi$-dimensions to `Gfunc` and `GprimeFunc`.
- `Papers/arxiv-2604.09899/LargeDimensions.lean`: probabilistic Chernoff/Borel–Cantelli and SLLN
  proofs of almost sure upper and lower large $\Phi$-dimensions, Hambly's Hausdorff dimension
  formula for `moranSet`, and almost sure comparisons with $D$.
- `Papers/arxiv-2604.09899/DependentRange.lean`: Section 4 dependent probability range theorems on
  `supG`, `infGprime`, and `moranSet`.
- `Papers/arxiv-2604.09899/IndependentGap.lean`: Section 5 preamble and Section 5.1 independent
  equicontractive range and dimension gap theorems for `supG` and `infGprime`.
- `Papers/arxiv-2604.09899/IndependentRange.lean`: Section 5.2 continuity, variational reduction
  to single probability vectors, boundary limits, and full interval attainment on `singleSupG` and
  `singleInfGprime`.
- `Papers/arxiv-2604.09899/RangeMeasures.lean`: end-to-end almost sure measure and set dimension
  theorems (`upperPhiDimMeasure`, `lowerPhiDimMeasure`, `upperPhiDimSet`, `lowerPhiDimSet`) for
  Sections 4 and 5.
- `Papers/arxiv-2604.09899/TwoSimilarities/Basic.lean`: Section 6.1 configuration `TwoSimConfig`,
  thresholds, condition indices, curves $f_j$, $G_p$, and upper envelope $M(p)$.
- `Papers/arxiv-2604.09899/TwoSimilarities/Transition.lean`: Lemma 26 calculus bounds, repaired
  Lemma 27 midpoint domination, and Section 6.2 left/right transitioning lemmas.
- `Papers/arxiv-2604.09899/TwoSimilarities/Algorithm.lean`: Section 6.3 finite descent
  minimization algorithm `TwoSimConfig.minAlgorithm`, correctness, uniqueness, and the Lemma 27
  tie-index counterexample.
- `Papers/arxiv-2604.09899/TwoSimilarities/Bridge.lean`: embedding of strongly separated
  `TwoSimConfig`s into `MoranIFSFamily`, exact equality of `singleSupG` and $M$, measure-level
  optimality of `minAlgorithm`, mirror symmetry remark, and weakly decreasing remark.
- `Papers/arxiv-2604.09899/TwoSimilarities/Examples.lean`: Section 6.4 Proposition 29 (combinatorial
  and measure-level), counterexample at $\beta_2 = \alpha_2$, and the two concrete Figure 1 model
  witnesses.

## Verification

- Built and checked with `lake build`,
  `lake exe runLinter --no-build`, `lake exe module-system`, and
  `lake exe axioms --module 'Papers.arxiv_2604_09899'` (using only standard Lean axioms
  `propext`, `Classical.choice`, `Quot.sound`).
