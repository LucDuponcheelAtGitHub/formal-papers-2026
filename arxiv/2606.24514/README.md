# Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic
Decomposition* by Mohamed Hamza Bandukara, Fredrik Dahlqvist, and Niki Omidvari
(`arXiv:2606.24514v1`) under standard Lean axioms.

## Source & Attribution

- **Title**: *Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition*
- **Author(s)**: Fredrik Dahlqvist, Mohamed Hamza Bandukara, Niki Omidvari
- **Copyright**: Copyright © 2026 Fredrik Dahlqvist, Mohamed Hamza Bandukara, Niki Omidvari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24514 (`arXiv:2606.24514v1`); DOI: https://doi.org/10.1007/978-3-032-35298-9_5; Quantitative Evaluation of Systems and Formal Modeling and Analysis of Timed Systems. QEST+FORMATS 2026. Lecture Notes in Computer Science, vol 16913. Springer
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, example, algorithm specification, input probability
distribution, and benchmark program in `arXiv:2606.24514v1` is formalized in Lean 4 under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external
megatheorems, using canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`
(`TauCeti.IsCAD`, `TauCeti.IsSemialgebraic`, `TauCeti.IsSemialgebraicMap`,
`TauCeti.Probability.uniformMeasure`, `TauCeti.Probability.triangularMeasure`,
`ProbabilityTheory.fourParamBetaMeasure`, `ProbabilityTheory.kolmogorovSmirnovDist`, and
`ProbabilityTheory.cdf`). Empirical wall-clock runtime measurements and external tool comparisons
(Mathematica, Py-CAD/QEPCAD, and PSI execution times in Table 1) are experimental metrics rather
than mathematical theorems; the mathematical objects underlying Section 5 and the Appendix (the
uniform, triangular, and $\mathrm{Beta}(2, 2, a, b)$ input distributions, the Kolmogorov–Smirnov
distance and its finite percentile-grid lower bound, all 14 benchmark programs, and exact
closed-form output cumulative distribution functions for representative benchmarks) are formalized
and proved.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
| :--- | :--- | :--- |
| Sections 2–3 (`\label{def:syntax}`, `sections/cad.tex`, `sections/stochastic.tex`) | `Papers/arxiv_2606_24514/Defs.lean` | Radical-free arithmetic and polynomial expressions (`ArithExpr`, `ArithExpr.IsPolynomial`, `ArithExpr.eval`, `ArithExpr.toMvPolynomial`, `ArithExpr.DenomNonzero`, `ArithExpr.toFraction`), program syntax and deterministic semantics (`Expr`, `Test`, `Prog`, `Expr.dsem`, `Test.dsem`, `Prog.dsem`), and joint CAD coordinate bijection (`jointEmbed`, `jointThreshold`, `jointInput`). |
| Section 2 (`\label{sec:prelim}`, `sections/cad.tex`) | `Papers/arxiv_2606_24514/Preliminaries.lean` | Rational normal form (`ArithExpr.eval_eq_div_toFraction`), quotient sign decomposition (`setOf_div_lt_zero_eq`), Proposition 1 (`isSemialgebraicMap_div`, `ArithExpr.isSemialgebraicMap_eval`, `isSemialgebraic_setOf_arithExpr_lt_zero`), joint sublevel hypographs (`isSemialgebraic_setOf_denomNonzero_and_arithExpr_lt_jointThreshold`), general sublevel CDF integral (`jointSublevelCdf`, `prodDensity`), and adapted CAD existence (`IsCADAdaptedToSets`, `IsCADAdaptedToPolys`, `exists_isCADAdaptedToPolys`, `exists_isCADAdaptedToSets`). |
| Section 2 (`\label{eq:independent}`, `sections/cad.tex`) | `Papers/arxiv_2606_24514/IndependentDensities.lean` | Analytic binary density formulas for independent random variables (`indepAddPdf`, `indepSubPdf`, `indepMulPdf`, `indepDivPdf`) and Fubini sublevel-CDF proofs for all four operations (`integral_Iio_indepAddPdf_eq_jointSublevelCdf`, `integral_Iio_indepSubPdf_eq_jointSublevelCdf`, `integral_Iio_indepMulPdf_eq_jointSublevelCdf`, `integral_Iio_indepDivPdf_eq_jointSublevelCdf`). |
| Section 2 (Example 1 & Figure 1 `\label{fig:cad_example}`, `sections/cad.tex`, `sections/figure.tex`) | `Papers/arxiv_2606_24514/UnitDiskCAD.lean` | Explicit 1-cell and 2-cell decompositions `unitDiskCAD1` and `unitDiskCAD2` of $\mathbb{R}^2$ adapted to the unit circle polynomial `x₁² + x₂² - 1`, unit circle, and closed unit disk (`isCAD_unitDiskCAD1`, `isCAD_unitDiskCAD2`, `isCADAdaptedToPolys_unitDiskCAD2`, `isCADAdaptedToSets_unitDiskCAD2`). |
| Section 2 (`\label{eq:CAD_CDF}`, `sections/cad.tex`) | `Papers/arxiv_2606_24514/CADIntegration.lean` | Semialgebraic measurability (`isSemialgebraic_measurableSet`), Lebesgue nullity of CAD section cells (`volume_image_cylinder_sectionSet_eq_zero`, `volume_of_mem_stackCells_eq_zero_of_base`), open-cell dichotomy (`IsCAD.isOpen_or_volume_eq_zero`), CAD threshold slicing (`cadSliceSnoc`, `IsCAD.fiber_snoc`, `setIntegral_jointSlice_sUnion_eq_sum_open`), and nested iterated Fubini sector integration (`setIntegral_image_cylinder_sectorSet_mul_eq_iterated`, `setIntegral_image_cylinder_sectorSet_castSucc_succ_intervalIntegral`). |
| Section 3 (`\label{sec:programs}`, `sections/stochastic.tex`) | `Papers/arxiv_2606_24514/StochasticPrograms.lean` | Variable lists $\mathrm{Var}(\mathrm{AST}(e))$ (`Expr.astLeaves`) and $\mathrm{Var}(e)$ (`Expr.varList`) with $M_e \le N_e$ (`numVars_le_numAstLeaves`), $\mathsf{copy}$ / $\mathsf{swap}$ wire factorization (`copyVal`, `swapVal`, `BookkeepingWire`, `Expr.exists_bookkeepingWire`) and bookkeeping map $\varphi_e$ (`Expr.bookkeeping`), two-step deterministic semantics `Expr.dsemLocal` (`dsemLocal_restrictVars`), pushforward semantics (`Expr.psemLocal`, `Expr.psem`), worked rational example $X_1 \div (X_1 + X_2)$ under `unif01ProdUnif23` (`xDivXAddY_psem_unif01ProdUnif23_Iio`), guard restriction $z_B$ (`zeroGuard`, `zeroGuard_withDensity`), and conditional program semantics (`Prog.psem`, `Prog.psem_eq_map_dsem`). |
| Section 4 (`\label{sec:algorithms}`, `sections/algorithm.tex`) | `Papers/arxiv_2606_24514/Algorithms.lean` | Proposition 2 (`isSemialgebraicMap_sqrt`, `Expr.isSemialgebraicMap_dsem`, `isSemialgebraic_setOf_expr_lt_zero`, `Test.isSemialgebraic_dsem`), single-step radical elimination analysis and repaired root-free equivalences (`paperSqrtElimSet`, `algoRemoveRootsSet`, `repairedSqrtElimNonnegSet`, `repairedSqrtElimSet`), initial support box (`supportBox`, `finiteSupportBox`, `isSemialgebraic_supportBox`), Algorithm 1 (`sasSet`, `sasJointSet`, `isSemialgebraic_sasSet`, `isSemialgebraic_sasJointSet`), and Proposition 3 (`psem_zeroGuard_Iio_eq_sasSet`, `psem_Iio_eq_sasSet`, `psem_pi_Iio_eq_sasSet`). |
| Section 4 & Section 2 | `Papers/arxiv_2606_24514/CADEvaluation.lean` | Algorithm 2 output CDF evaluation (`progCdf`, `progCdf_eq_measureReal_sasSet`, `progCdf_withDensity_eq_setIntegral`, `exists_isCADAdapted_sasJointSet`, `sasSet_eq_biUnion_cad_slices`, `progCdf_eq_sum_open_cad_cells`, `exists_open_cad_cells_progCdf_eq_sum`). |
| Section 5 (`\label{sec:experiments}`, `sections/experiment.tex`) | `Papers/arxiv_2606_24514/Distributions.lean` | Canonical uniform $\mathrm{U}(a, b)$ (`TauCeti.Probability.uniformPDFReal`, `TauCeti.Probability.uniformMeasure`), symmetric triangular $\mathrm{T}(a, b)$ (`TauCeti.Probability.triangularPDFReal`, `TauCeti.Probability.triangularMeasure` at mode $(a + b) / 2$, alongside printed split-point analysis `paperTriangularPdf`), and $\mathrm{Beta}(2, 2, a, b)$ (`ProbabilityTheory.fourParamBetaPDFReal 2 2`, `ProbabilityTheory.fourParamBetaMeasure 2 2`) distributions, plus Kolmogorov–Smirnov distance (`ProbabilityTheory.kolmogorovSmirnovDist`) and finite percentile-grid estimator (`ksGridEstimate`, `ksGridEstimate_le_kolmogorovSmirnovDist`, `equidistantGrid`, `ksGridEstimate_empirical_le`). |
| Section 1 (`getMeasurement`), Section 5, & Appendix | `Papers/arxiv_2606_24514/Benchmarks.lean` | All 14 benchmark programs (`taylorExpProg`, `taylorSinProg`, `taylorCosProg`, `taylorLogProg`, `sumProg`, `xbyxyProg`, `nonlin1Prog`, `bspline3Prog`, `cav10Prog`, `dopplerProg`, `rigidBody1Prog`, `vectorNormProg`, `changeGyroProg`, `getMeasProg`), atomless CDF bridge (`cdf_eq_real_Iio_of_noAtoms`), and exact closed-form output CDFs (`bspline3Prog_psem_uniformMeasure_Iio`, `nonlin1Prog_psem_uniformMeasure_Iio`, `cav10Prog_psem_uniformMeasure_Iio`). |
| Umbrella export | `Papers/arxiv_2606_24514.lean` | Re-exports all 10 submodules above. |

## Formalization Notes

See [Formalization Notes](#formalization-notes) for details on two minor formula discrepancies in `arXiv:2606.24514v1`
(the omitted sign quadrant $e_1 > 0 \wedge e_2 < 0 \wedge e_3 < 0$ in the displayed single-step
square-root elimination formula of Section 4, and the printed split point $a + (a + b)/2$ in the
symmetric triangular PDF of Section 5), together with their Lean counterexamples and repaired
equivalences.

This document records two minor formula discrepancies noted during the Lean 4 formalization of
*Exact Evaluation of Probabilistic Programs with Cylindrical Algebraic Decomposition* by Mohamed
Hamza Bandukara, Fredrik Dahlqvist, and Niki Omidvari (`arXiv:2606.24514v1`). In both cases, the
main theoretical claims of the paper (Proposition 2 on the semialgebraicity of radical inequality
loci, Proposition 3 on the semantic correctness of recursive semi-algebraic set construction, and
valid probability density normalization on $[a, b]$) hold cleanly once the intended sign and
midpoint conditions are written out explicitly.

---

### 1. Sign Branches in Single-Step Square-Root Elimination (Section 4, Proof of Proposition 2 and Algorithm 1 `RemoveRoots`)

- **Source location (`arXiv:2606.24514v1`)**:
  - Section 4 (`sections/algorithm.tex`, lines 66–70, proof of Proposition 2 `\label{prop:sqrt_free}`):
    $$
    \begin{aligned}
    \{x \in \mathbb{R}^k \mid (\sqrt{e_1(x)} \times e_2(x)) + e_3(x) < 0\}
    &= \{x \in \mathbb{R}^k \mid e_1(x) > 0 \wedge e_2(x) > 0 \wedge e_3(x) < 0 \wedge e_1(x)(e_2(x))^2 < (e_3(x))^2\} \\
    &\cup \{x \in \mathbb{R}^k \mid e_1(x) > 0 \wedge e_2(x) < 0 \wedge e_3(x) > 0 \wedge e_1(x)(e_2(x))^2 > (e_3(x))^2\}.
    \end{aligned}
    $$
  - Section 4 (`sections/algorithm.tex`, lines 46–47, Algorithm 1 `\label{algo:SAS}`, function
    `RemoveRoots`):
    $$
    I_1 \gets e_1 > 0 \wedge e_2 > 0 \wedge e_1 e_2^2 < e_3^2, \qquad
    I_2 \gets e_1 > 0 \wedge e_2 < 0 \wedge e_1 e_2^2 > e_3^2.
    $$
- **Discrepancy explanation**:
  1. In the displayed equation in the proof of Proposition 2, the two right-hand branches are sound
     (`paperSqrtElimSet_subset`), and the statement of Proposition 2 itself
     (`isSemialgebraic_setOf_expr_lt_zero`) is true as stated. However, the displayed two-branch
     union omits the sign quadrant $e_1(x) > 0 \wedge e_2(x) < 0 \wedge e_3(x) < 0$: when both
     $\sqrt{e_1(x)}\,e_2(x) < 0$ and $e_3(x) < 0$, their sum is strictly negative regardless of the
     relative magnitude of $e_1(x)(e_2(x))^2$ and $(e_3(x))^2$. It also omits the non-strict
     boundary cases $e_1(x) = 0$ or $e_2(x) = 0$ with $e_3(x) < 0$ (which occur when the reduction
     rule sets $e_1 = 0$ on radical-free terms) and $e_3(x) = 0$ with $e_1(x) > 0 \wedge e_2(x) < 0$.
  2. In the pseudocode of `RemoveRoots` in Algorithm 1, the sign conditions $e_3 < 0$ (in $I_1$)
     and $e_3 > 0$ (in $I_2$) are omitted. Without $e_3 < 0$, branch $I_1$ includes points with
     $e_1 > 0, e_2 > 0, e_3 > 0$, and $e_1 e_2^2 < e_3^2$, where
     $\sqrt{e_1}\,e_2 + e_3 > 0$; conversely, when $e_1 > 0, e_2 < 0, e_3 < 0$, and
     $e_1 e_2^2 \le e_3^2$, neither $I_1$ nor $I_2$ holds even though
     $\sqrt{e_1}\,e_2 + e_3 < 0$.
- **Lean counterexamples and repaired statements (`Papers/arxiv_2606_24514/Algorithms.lean`)**:
  - `Papers.arxiv_2606_24514.paperSqrtElimSet_ne_sqrtAffineLtZeroNonnegSet`: on $k = 1$ with
    $e_1(x) = x_0$, $e_2(x) = -1$, $e_3(x) = -1$ at $x_0 = 1$, $e_1(x) = 1 > 0$ and
    $\sqrt{1}\cdot(-1) + (-1) = -2 < 0$, yet $x \notin \mathrm{paperSqrtElimSet}\ e_1\ e_2\ e_3$.
  - `Papers.arxiv_2606_24514.paperSqrtElimSet_ne_of_zero_radicand`: boundary witness for
    $e_1 = 0, e_2 = 1, e_3 = -1$.
  - `Papers.arxiv_2606_24514.algoRemoveRootsSet_not_subset_sqrtAffineLtZeroSet`: on $k = 1$ with
    $e_1(x) = x_0, e_2(x) = 1, e_3(x) = 2$ at $x_0 = 1$, $x \in \mathrm{algoRemoveRootsSet}\ e_1\ e_2\ e_3$
    while $\sqrt{1}\cdot 1 + 2 = 3 \not< 0$.
  - `Papers.arxiv_2606_24514.sqrtAffineLtZeroNonnegSet_not_subset_algoRemoveRootsSet`: on $k = 1$
    with $e_1(x) = x_0, e_2(x) = -1, e_3(x) = -2$ at $x_0 = 1$, $\sqrt{1}\cdot(-1) - 2 = -3 < 0$
    while $x \notin \mathrm{algoRemoveRootsSet}\ e_1\ e_2\ e_3$.
  - Repaired root-free equivalence:
    `Papers.arxiv_2606_24514.sqrtAffineLtZeroNonnegSet_eq_repairedSqrtElimNonnegSet` and
    `Papers.arxiv_2606_24514.sqrtAffineLtZeroSet_eq_repairedSqrtElimSet`, together with the full
    semialgebraicity theorem `Papers.arxiv_2606_24514.isSemialgebraic_setOf_expr_lt_zero`.

---

### 2. Midpoint Threshold in the Displayed Triangular Density Formula (Section 5)

- **Source location (`arXiv:2606.24514v1`)**:
  - Section 5 (`sections/experiment.tex`, lines 7–10):
    $$
    f_{\mathrm{T}}(x) = \begin{cases}
      \dfrac{4(x - a)}{(b - a)^2} & \text{if } a < x \le a + \nicefrac{(a + b)}{2}, \\[6pt]
      \dfrac{4(b - x)}{(b - a)^2} & \text{if } a + \nicefrac{(a + b)}{2} < x \le b.
    \end{cases}
    $$
- **Discrepancy explanation**:
  The midpoint of the interval $[a, b]$ is $\tfrac{a + b}{2} = a + \tfrac{b - a}{2}$, whereas the
  displayed formula writes $a + \tfrac{a + b}{2}$. When $a = 0$ (as in the benchmarks on $[0, 1]$,
  $[0, \pi/2]$, $[0, 999]$, and $[0, 10]$), the two expressions are identical
  (`paperTriangularPdf_zero_eq`). When $a \ne 0$, such as on $[a, b] = [1, 2]$ used for the
  `sum` benchmark with triangular inputs $x_i \sim \mathrm{T}(1, 2)$ in Table 1 and the Appendix
  (`sections/appendix.tex`, line 131), the threshold $a + \tfrac{a + b}{2} = \tfrac{5}{2}$ lies
  strictly to the right of $b = 2$, so the printed function does not integrate to $1$ (integrating
  to $2$ on $(1, 2]$ and to $\tfrac{9}{2}$ on $\mathbb{R}$).
- **Lean counterexamples and repaired statements (`Papers/arxiv_2606_24514/Distributions.lean`)**:
  - `Papers.arxiv_2606_24514.paperTriangularPdf_zero_eq`: agreement when $a = 0$.
  - `Papers.arxiv_2606_24514.setIntegral_paperTriangularPdf_one_two_Ioc` and
    `Papers.arxiv_2606_24514.setIntegral_paperTriangularPdf_one_two_Ioc_ne_one`: on $(1, 2]$,
    $\int_{(1, 2]} f_{\mathrm{T}}^{\mathrm{printed}}(x)\,dx = 2 \ne 1$.
  - `Papers.arxiv_2606_24514.integral_paperTriangularPdf_one_two` and
    `Papers.arxiv_2606_24514.integral_paperTriangularPdf_one_two_ne_one`: over $\mathbb{R}$,
    $\int_{\mathbb{R}} f_{\mathrm{T}}^{\mathrm{printed}}(x)\,dx = \tfrac{9}{2} \ne 1$.
  - Repaired symmetric triangular density with midpoint $\tfrac{a + b}{2}$ using canonical
    `TauCeti.Probability.triangularPDFReal` and `TauCeti.Probability.triangularMeasure`:
    `Papers.arxiv_2606_24514.triangularPDFReal_midpoint_eq`,
    `Papers.arxiv_2606_24514.integral_triangularPDFReal_midpoint`, and
    `Papers.arxiv_2606_24514.isProbabilityMeasure_triangularMeasure_midpoint`.
