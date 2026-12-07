# On the Formal Definition of Average Function for Interval Data (`arXiv:2610.30138v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergio F. Alonso, Susana Montes, and Susana Diaz-Vazquez,
*On the formal definition of average function for interval data*, `arXiv:2610.30138v1`.

## Formalization Notes

The notes below record statement and numerical discrepancies observed in the compiled LaTeX source
`251209_main_AveragesID.tex` of Sergio F. Alonso, Susana Montes, and Susana Diaz-Vazquez,
*On the formal definition of average function for interval data* (`arXiv:2610.30138v1`), together
with their verified counterexamples and sharp amended formulations in
`namespace Papers.arxiv_2610_30138`.

1. **Section 5.1, Example 2, paragraphs 3–4 (`251209_main_AveragesID.tex`, lines 883–890, `arXiv:2610.30138v1`) — binary strict monotonicity of component functions on $\mathbb{R}^2$**:
   - *Source text*: Defines $f(x, y) = -e^{-x}, g(x, y) = e^{-x}$ (lines 883–885) and
     $f(x, y) = -e^x, g(x, y) = e^x$ (lines 887–890) on $\mathbb{R}^2$, states that $f$ (resp. $g$)
     is strictly increasing while $g$ (resp. $f$) is strictly decreasing, and concludes that the
     monotonicity hypothesis on $g$ in Proposition 7(i) and on $f$ in Proposition 7(ii) is
     necessary.
   - *Discrepancy*: Under Definition 8 (lines 355–356), a binary function on $\mathbb{R}^2$ is
     strictly increasing only when it increases strictly in *every* coordinate $i \in \{1, 2\}$.
     Because $(x, y) \mapsto -e^{-x}$ and $(x, y) \mapsto e^x$ are independent of the second
     coordinate $y$ (e.g. $f(0, 0) = -1 = f(0, 1)$), neither literal component satisfies binary
     strict monotonicity on $\mathbb{R}^2$.
   - *Counterexamples & adjusted formulations* (`IntervalAverage.lean`):
     `not_isOrderIncreasing_lex1Le_example2cSepOp` and
     `not_isOrderIncreasing_lex2Le_example2dSepOp` verify both the literal reversals and the failure
     of `IsStrictOrderIncreasing (· < ·)` on `Fin 2 → ℝ` for $(x, y) \mapsto -e^{-x}$ and
     $(x, y) \mapsto e^x$; `example2cRepairedSepOp` ($f(x, y) = -e^{-(x + y)}$,
     $g(x, y) = e^{-(x + y)}$) together with `not_isOrderIncreasing_lex1Le_example2cRepairedSepOp`
     and `example2dRepairedSepOp` ($f(x, y) = -e^{x + y}$, $g(x, y) = e^{x + y}$) together with
     `not_isOrderIncreasing_lex2Le_example2dRepairedSepOp` provide globally well-defined binary
     separable operators on $\mathcal{L}(\mathbb{R})^2$ whose strictly increasing component is
     strictly increasing in both variables while the other component is strictly decreasing in both
     variables, failing $\preceq_{\mathrm{Lex1}}$- and $\preceq_{\mathrm{Lex2}}$-monotonicity on
     the exact input pairs $([0, 1], [0, 2])$ vs. $([0, 2], [0, 2])$ and $([-2, 0], [-2, 0])$ vs.
     $([-1, 0], [-2, 0])$.

2. **Section 5.1, Example 3 (`251209_main_AveragesID.tex`, lines 897–909, `arXiv:2610.30138v1`) — global well-definedness of separable components on $\mathcal{L}(\mathbb{R})^2$**:
   - *Source text*: Defines $f(x, y) = x + e^y$ and $g(x, y) = e^x + y$ and states that the
     separable function $h : \mathcal{L}(\mathbb{R})^2 \to \mathcal{L}(\mathbb{R})$ with lower and
     upper component functions $f$ and $g$ is not $\preceq_{XY}$-increasing, evaluating $h$ at
     $([-1, 3], [0, 0])$ and $([1, 2], [0, 0])$.
   - *Discrepancy*: By Definition 23 (`\label{def:separable}`, lines 726–732), a separable operator
     $h : \mathcal{L}(\mathbb{R})^2 \to \mathcal{L}(\mathbb{R})$ requires
     $f(\underline{a}_1, \underline{a}_2) \le g(\overline{a}_1, \overline{a}_2)$ for every pair of
     intervals $([\underline{a}_1, \overline{a}_1], [\underline{a}_2, \overline{a}_2]) \in
     \mathcal{L}(\mathbb{R})^2$. At $([0, 0], [2, 2]) \in \mathcal{L}(\mathbb{R})^2$, however,
     $f(0, 2) = e^2 > 3 = e^0 + 2 = g(0, 2)$, so no global operator
     $h : \mathcal{L}(\mathbb{R})^2 \to \mathcal{L}(\mathbb{R})$ has components $(f, g)$.
   - *Counterexample & adjusted formulation* (`IntervalAverage.lean`):
     `example3_not_globally_valid_components` proves that $(f, g)$ fails endpoint order at
     $([0, 0], [2, 2])$; `example3_paper_pair_reversal` verifies the source's $\preceq_{XY}$
     reversal $[2, e^2] \prec_{XY} [0, e^3]$ on the evaluated inputs $([-1, 3], [0, 0])$ and
     $([1, 2], [0, 0])$; and `example3RepairedSepOp` ($f(x, y) = x + y$, $g(x, y) = e^x + y$)
     together with `not_isOrderIncreasing_xuYagerLe_example3RepairedSepOp` provides a globally
     well-defined separable operator on $\mathcal{L}(\mathbb{R})^2$ with strictly increasing
     components that fails $\preceq_{XY}$-monotonicity on the same input pair.

3. **Section 5.4, Proposition 17 (`251209_main_AveragesID.tex`, lines 1379–1381, `arXiv:2610.30138v1`) — even-arity midpoint monotonicity for $\mathrm{Median}_{\preceq_{to}}$**:
   - *Source statement*: *"For any total order $\preceq_{to}$ on $\mathcal{L}(\mathbb{R})$,
     $\mathrm{Median}_{\preceq_{to}}$ is a $\preceq_{to}$-average."*
   - *Discrepancy*: For even arity $n = 2m$, Definition 27 (line 1373) defines
     $\mathrm{Median}_{\preceq_{to}}$ as the arithmetic midpoint of the two central
     $\preceq_{to}$-sorted intervals. An arbitrary total order — even a continuously generated
     admissible total order (`IsGeneratedAdmissibleOrder`) — need not preserve arithmetic midpoints.
     Under `cubicAdmissibleLe` (comparing $\underline{a}^3 + \overline{a}^3$ first and
     $\underline{a}$ second), $[0, 5/8] \prec [1/2, 1/2]$ because $(5/8)^3 = 125/512 < 1/4 =
     (1/2)^3 + (1/2)^3$, yet taking midpoints with $[0, 1]$ gives $[0, 13/16]$ vs. $[1/4, 3/4]$
     with $(13/16)^3 = 2197/4096 > 1792/4096 = (1/4)^3 + (3/4)^3$, reversing the order for every
     even arity $n \ge 2$.
   - *Counterexample & adjusted formulations* (`Median.lean`):
     `instIsAdmissibleOrderCubicAdmissibleLe`, `isGeneratedAdmissibleOrder_cubicAdmissibleLe`,
     `not_isOrderIncreasing_onticMedian_cubicAdmissibleLe_of_even`, and
     `not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even` establish the even-arity
     counterexample on subintervals of $[0, 1]$. Conversely, `isIntervalAverage_onticMedian_of_odd`
     proves Proposition 17 unconditionally for all odd arities $n$,
     `forall_isIntervalAverage_onticMedian_iff` proves that $\mathrm{Median}_{\preceq_{to}}$ is a
     $\preceq_{to}$-average across all arities $n \ge 1$ if and only if $\preceq_{to}$ preserves
     interval midpoints, and `isIntervalAverage_onticMedian_alphaBetaLe` (with specializations to
     `lex1Le`, `lex2Le`, and `xuYagerLe`) proves it across all arities for every generated order
     $\preceq_{\alpha,\beta}$ ($\alpha \neq \beta$).

4. **Section 5.4 prose & Summary Tables 1–2 (`251209_main_AveragesID.tex`, lines 1431, 1532, and 1538–1547, `arXiv:2610.30138v1`) — binary arity for $\mathrm{Median}^*$ and boundary parameters in Table 2**:
   - *Source text*: Line 1431 (and Summary Table 1, line 1532) states without arity restriction
     that $\mathrm{Median}^*$ is not $\preceq_{\alpha,\beta}$-increasing for any $\alpha \in [0, 1]$
     with $\beta \neq \alpha$; Summary Table 2 (lines 1538–1547) marks odd-$m$ ($m \ge 3$)
     $m\mathrm{PM}$ on $\mathcal{L}(\mathbb{R})^n$ as failing to be a $\preceq_{\alpha+}$-average
     or $\preceq_{\alpha-}$-average without repeating Table 1's interior restriction
     $\alpha \in (0, 1)$.
   - *Discrepancy*: For binary tuples ($n = 2$), $\mathrm{Median}^*(a_1, a_2) =
     \frac{1}{2}(a_1 + a_2)$ coincides identically with the arithmetic mean $1\mathrm{PM}$ and
     therefore *is* an $\preceq_{\alpha,\beta}$-average for all $\alpha \neq \beta$; the failure
     holds if and only if $n \ge 3$. Similarly, on the full parameter domains $\alpha \in [0, 1)$
     of $\preceq_{\alpha+}$ and $\alpha \in (0, 1]$ of $\preceq_{\alpha-}$ (lines 329–338), the
     boundary values $\alpha = 0$ ($\preceq_{0+} = \preceq_{\mathrm{Lex1}}$) and $\alpha = 1$
     ($\preceq_{1-} = \preceq_{\mathrm{Lex2}}$) yield averages for odd $m \ge 3$ by Proposition 13,
     whereas every interior parameter $\alpha \in (0, 1)$ fails for $n \ge 2$.
   - *Counterexamples & sharp characterizations* (`Median.lean`, `OrderClassification.lean`):
     `separableMedian_fin_two`, `isIntervalAverage_separableMedian_alphaBetaLe_of_le_two`,
     `not_isIntervalAverage_separableMedian_alphaBetaLe`, and
     `isIntervalAverage_separableMedian_alphaBetaLe_iff` establish the exact threshold $n \le 2$
     vs. $n \ge 3$; `table2_powerMean_odd_interior`,
     `isIntervalAverage_powerMean_alphaPlusLe_iff`, and
     `isIntervalAverage_powerMean_alphaMinusLe_iff` establish the exact interior failure and
     endpoint characterizations for $\preceq_{\alpha+}$ and $\preceq_{\alpha-}$.

5. **Section 6 (`251209_main_AveragesID.tex`, lines 1634–1635, 1651, and 1657, `arXiv:2610.30138v1`) — numerical evaluations on the 10-day PM2.5 dataset**:
   - *Source text*: Evaluates five aggregations on the 10-day PM2.5 dataset in Table 1
     (`\label{tab:pm25data}`, lines 1612–1621), reporting $1\mathrm{PM} = [123.2 / 10, 159.2 / 10]
     = [12.32, 15.92]$, $\mathrm{Median}^* = [12.3, 15.85]$, and $2\mathrm{PM} =
     [\sqrt{1527.34 / 10}, \sqrt{2559.91 / 10}] = [12.38, 16.03]$ (alongside
     $\mathrm{Inf}_{Lo} = [11.7, 14.9]$ and $\mathrm{Sup}_{Lo} = [13.5, 17.2]$, which match
     exactly).
   - *Discrepancy*: For the ten intervals tabulated in Table 1:
     1. $\sum_{j=1}^{10} \underline{a}_j = 125.2$ (not $123.2$), so $1\mathrm{PM} = [12.52, 15.92]$.
     2. The sorted lower bounds have 5th and 6th entries $12.3$ and $12.8$ (midpoint $12.55$, not
        $12.3$), and the sorted upper bounds have 5th and 6th entries $15.8$ and $16.0$ (midpoint
        $15.9$, not $15.85$), so $\mathrm{Median}^* = [12.55, 15.9]$.
     3. The sums of squares are $\sum_{j=1}^{10} \underline{a}_j^2 = 1571.18$ and
        $\sum_{j=1}^{10} \overline{a}_j^2 = 2539.48$ (not $1527.34$ and $2559.91$), so
        $2\mathrm{PM} = [\sqrt{1571.18 / 10}, \sqrt{2539.48 / 10}] \approx [12.53, 15.94]$
        (and the displayed intermediate radicals $\sqrt{152.734} \approx 12.36$ and
        $\sqrt{255.991} \approx 16.00$ also differ from $[12.38, 16.03]$).
   - *Counterexamples & exact evaluations* (`Application.lean`):
     `sum_pm25Lower`, `arithmeticMean_pm25Data`, and `arithmeticMean_pm25Data_ne_paper`;
     `separableMedian_pm25Data` and `separableMedian_pm25Data_ne_paper`; and `sum_sq_pm25Lower`,
     `sum_sq_pm25Upper`, `rms_pm25Data`, `rms_pm25Data_bounds`, `rms_pm25Data_ne_paper`, and
     `paper_rms_radicands_ne_paper_decimals`.

## Source & Attribution

- **Title**: *On the formal definition of average function for interval data*
- **Author(s)**: Sergio F. Alonso, Susana Montes, Susana Diaz-Vazquez
- **Copyright**: Copyright © 2026 Sergio F. Alonso, Susana Montes, Susana Diaz-Vazquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30138 (`arXiv:2610.30138v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, propositions, corollaries, lemmas, remarks, examples, summary classification
tables, and worked Section 6 dataset aggregations of `arXiv:2610.30138v1` are formalized inside
`namespace Papers.arxiv_2610_30138` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), stated on canonical interval and order-statistic carriers (`NonemptyInterval ℝ`,
`ProbabilityTheory.centralSampleMedian`, `ProbabilityTheory.sampleMean`, and
`TauCeti.orderStatistic`). Statement and numerical discrepancies encountered in `arXiv:2610.30138v1`
are documented alongside compiling counterexamples and sharp amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`arXiv:2610.30138v1`) | Lean Module | Highlights |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`), Section 3 (`Average functions for numbers`), Section 4 core defs, Section 5.1 Props 5–7 | `Papers/arxiv_2610_30138/Preliminaries.lean` | `PosInterval`, `SubInterval`, `InducesLattice`, `latticeLe`, `lex1Le`, `lex2Le`, `xuYagerLe`, `IsAdmissibleOrder`, `IsGeneratedAdmissibleOrder`, `atanassovK`, `alphaBetaLe`, `alphaPlusLe`, `alphaMinusLe`, `numAverage_tfae`, `IsIntervalAverage`, `IsSeparableWith`, `isIdempotent_iff_components`, `isOrderIncreasing_latticeLe_iff_components`, `isOrderIncreasing_lex1Le_of_components`, `isOrderIncreasing_lex2Le_of_components` |
| Section 4 (Defs 18–22, Props 2–4, Remark 1), Section 5.1 (Remark 2, Examples 1–3), Section 5.2 (Prop 8, Examples 4–5) | `Papers/arxiv_2610_30138/IntervalAverage.lean` | `orderMin`, `orderMax`, `orderInf`, `orderSup`, `latticeInf`, `latticeSup`, `orderInf_latticeLe_eq_latticeInf`, `orderSup_latticeLe_eq_latticeSup`, `isOrderInternal_iff_isIdempotent`, `not_isSeparable_orderMin_lex1Le`, `not_isSeparable_orderMin_lex2Le`, `example2cRepairedSepOp`, `example2dRepairedSepOp`, `example3RepairedSepOp`, `isIntervalAverage_orderInf`, `isIntervalAverage_orderSup`, `not_isIntervalAverage_latticeInf_alphaBetaLe`, `not_isIntervalAverage_latticeSup_alphaBetaLe` |
| Section 5.3 (`The generalized power mean`: Defs 24–26, Props 9 & 13–16, Cors 10–12, Remark 3, Examples 6–8) | `Papers/arxiv_2610_30138/PowerMean.lean` | `intervalPow`, `intervalPow_eq_sInf_max`, `coe_intervalPow_eq_image`, `intervalRoot`, `powerMean`, `arithmeticMean`, `powerMean_endpoints`, `isIntervalAverage_powerMean_of_odd`, `not_isIdempotent_powerMean_of_even`, `not_isOrderIncreasing_admissible_powerMean_of_even`, `powerMean_characterization`, `posPowerMean`, `isIntervalAverage_posPowerMean`, `not_isOrderIncreasing_posPowerMean_alphaBetaLe` |
| Section 5.4 (`The median`: Defs 27–28, Props 17–18, Lemma 19, Example 9) | `Papers/arxiv_2610_30138/Median.lean` | `sortedInterval`, `onticMedian`, `cubicAdmissibleLe`, `not_isIntervalAverage_onticMedian_cubicAdmissibleLe_of_even`, `isIntervalAverage_onticMedian_of_odd`, `forall_isIntervalAverage_onticMedian_iff`, `isIntervalAverage_onticMedian_alphaBetaLe`, `separableMedian`, `isIntervalAverage_separableMedian_latticeLe`, `sortedChainMedian_eq_separableMedian`, `onticMedian_eq_separableMedian_of_latticeLe_chain`, `not_isIntervalAverage_separableMedian_alphaBetaLe` |
| Section 5.4 Example 9 parametric family & Section 5 Summary Tables 1–4 | `Papers/arxiv_2610_30138/OrderClassification.lean` | `example9_lex1Le_reversal`, `example9_lex2Le_reversal`, `example9_alphaPlusLe_parametric_reversal`, `isIntervalAverage_separableMedian_alphaBetaLe_iff`, `table1_orderMin`–`table1_separableMedian`, `table2_powerMean_odd_interior`, `isIntervalAverage_powerMean_alphaPlusLe_iff`, `isIntervalAverage_powerMean_alphaMinusLe_iff`, `table3_powerMean_even`, `table4_posPowerMean` |
| Section 6 (`Application Example: Aggregation of Air Pollution Interval Data`) | `Papers/arxiv_2610_30138/Application.lean` | `pm25Data`, `pm25PosData`, `arithmeticMean_pm25Data`, `latticeInf_pm25Data`, `latticeSup_pm25Data`, `separableMedian_pm25Data`, `rms_pm25Data`, `epistemic_enclosure_pm25Data`, `pm25Data_summary_ordering` |
| Umbrella export | `Papers/arxiv_2610_30138.lean` | Re-exports all modules of `Papers.arxiv_2610_30138` |
