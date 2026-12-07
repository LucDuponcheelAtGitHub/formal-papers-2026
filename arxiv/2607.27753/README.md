# Franklin's Identity for $n$-Color Partitions and Companion Beck-Type Identities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Cristina Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion Beck-type identities* (`arXiv:2607.27753v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_27753`.

## Formalization Notes

The notes below record statement discrepancies encountered in the compiled LaTeX source `n_color_Ballantine_Tauraso.tex` (`arXiv:2607.27753v1`) of Cristina Ballantine and Roberto Tauraso, *Franklin's identity for $n$-color partitions and companion Beck-type identities*. Both discrepancies occur in intermediate combinatorial proof steps; all main theorems (Theorem 2.1, Theorem 3.1, and Theorem 4.1) hold verbatim as stated and are proved in full under standard Lean axioms.

### 1. Extraneous fiber-cardinality factors in intermediate reindexing identities (Section 3)

- **Source location**: `n_color_Ballantine_Tauraso.tex`, lines 270, 274, and 283–284 (`arXiv:2607.27753v1`), Equations (8) and (9) in the combinatorial proof of Theorem 3.1.
- **Printed claims**:
  - Line 270, Equation (8), writes:
    $$\sum_{s\geq 0}\sum_{\beta\in \mathcal A_{j,r}(s)}\ell(\beta)|\mathcal O^\beta_{j,r}(m)| = \sum_{\lambda\in \mathcal O_{j,r}(m)}\ell(\lambda^{r\mid})|\mathcal O^{\lambda^{r\mid}}_{j,r}(m)|.$$
  - Line 274 writes $\eta \in \mathcal{O}^{\widehat{^{u,t}\eta}}_{j+1,r}(m)$ for $\eta \in \mathcal{O}_{j,r}(m)$ and $^{u,t}\eta \in \mathcal{A}_{j,r}(s)$.
  - Lines 283–284, Equation (9), carry the corresponding factor $|\mathcal{O}^{\lambda^{r\mid}}_{j,r}(m)|$ in the intermediate lines
    $$\sum_{\lambda\in \mathcal O_{j,r}(m)}\Big((\ell(\lambda^{r\mid})-j)|\mathcal O^{\lambda^{r\mid}}_{j,r}(m)|-\ell(\lambda^{r\mid})|\mathcal O^{\lambda^{r\mid}}_{j,r}(m)|\Big) = -j\sum_{\lambda\in \mathcal O_{j,r}(m)}|\mathcal O^{\lambda^{r\mid}}_{j,r}(m)|,$$
    before equating the result to $-j|\mathcal{O}_{j,r}(m)|$ on line 285.
- **Mathematical note**: Because every $\lambda \in \mathcal{O}_{j,r}(m)$ appears in exactly one fiber $\mathcal{O}^\beta_{j,r}(m)$ (namely for $\beta = \lambda^{r\mid}$), expanding $|\mathcal{O}^\beta_{j,r}(m)|$ as a sum over $\lambda \in \mathcal{O}^\beta_{j,r}(m)$ counts each $\lambda \in \mathcal{O}_{j,r}(m)$ once with weight $\ell(\lambda^{r\mid})$ in Equation (8) and $\ell(\lambda^{r\mid}) - j$ times in $\sum_{s,\beta} |\mathcal{O}^{\hat{\beta}}_{j,r}(m)|$, rather than with an extra factor $|\mathcal{O}^{\lambda^{r\mid}}_{j,r}(m)|$. Likewise, on line 274 the stratum subscript on $\mathcal{O}^{\widehat{^{u,t}\eta}}_{j+1,r}(m)$ should be $j$ ($\mathcal{O}^{\widehat{^{u,t}\eta}}_{j,r}(m)$), matching line 275. Theorem 3.1 (Equation (3)) itself is unaffected.
- **Formal counterexample and repair (standard Lean axioms)**:
  - `Papers.arxiv_2607_27753.unrepaired_bjr3_bjr4_counterexample` (`Papers/arxiv_2607_27753/BeckFirst.lean`) evaluates $(r, j, m) = (2, 1, 4)$, showing that the left-hand side of Equation (8) equals $6$ while the printed right-hand side equals $8$, and that the printed intermediate expression $-j\sum_{\lambda \in \mathcal{O}_{1,2}(4)} |\mathcal{O}^{\lambda^{2\mid}}_{1,2}(4)|$ equals $-7$ while $-j|\mathcal{O}_{1,2}(4)|$ equals $-5$.
  - `Papers.arxiv_2607_27753.sum_mul_card_divisibleExactFiberSet_eq` and `Papers.arxiv_2607_27753.sum_divisibleAugmentedSame_sub_exactFiber_eq` (`Papers/arxiv_2607_27753/BeckFirst.lean`) formalize the corrected reindexing identities without the extraneous factor $|\mathcal{O}^{\lambda^{r\mid}}_{j,r}(m)|$, completing the combinatorial proof of Theorem 3.1 (`Papers.arxiv_2607_27753.first_beck_identity`).

### 2. Closed interval endpoint in the construction of $\tau^s_{b_k}$ (Section 4)

- **Source location**: `n_color_Ballantine_Tauraso.tex`, line 394 (`arXiv:2607.27753v1`), combinatorial proof of Theorem 4.1 (case $j = 0$).
- **Printed claim**: Given $\lambda \in \mathcal{D}_{0,r}(m)$ and primitive part $b_k \in \mathbb{Z}_c^{r\nmid}$ whose powers appearing in $\lambda$ are $r^{t_1}(b_k), \dots, r^{t_p}(b_k)$ ($0 \le t_1 < \dots < t_p$), line 394 defines $\tau^s_{b_k}$ ($1 \le s \le p - 1$) by removing one part equal to $r^{t_{s+1}}(b_k)$, inserting $r$ parts equal to $r^{t_s}(b_k)$, and inserting $r - 1$ parts equal to $r^i(b_k)$ "for each integer $i \in [t_s + 1, t_{s+1}]$", and line 398 asserts $|\tau^s_{b_k}| = |\lambda| = m$.
- **Mathematical note**: Including the upper endpoint $i = t_{s+1}$ inserts $r - 1$ copies of $r^{t_{s+1}}(b_k)$ in addition to removing one copy, increasing the total part-size sum by $(r - 1) b r^{t_{s+1}} > 0$ and preventing the carry-chain inverse algorithm (lines 405–411) from recovering $\lambda$. The intended index range is the half-open interval $[t_s + 1, t_{s+1})$ (i.e., $t_s + 1 \le i \le t_{s+1} - 1$), matching Yang (2019). Theorem 4.1 (Equation (10)) itself is unaffected.
- **Formal counterexample and repair (standard Lean axioms)**:
  - `Papers.arxiv_2607_27753.unrepaired_tau_closed_interval_counterexample` (`Papers/arxiv_2607_27753/BeckSecondZero.lean`) verifies at $r = 2$, $m = 3$, $\lambda = (2_2, 1_1) \in \mathcal{D}_{0,2}(3)$, $b_k = 1_1$ ($t_1 = 0$, $t_2 = 1$, $s = 1$) that the closed interval `Finset.Icc 1 1` produces part-size sum $5 \ne 3$, whereas the half-open interval `Finset.Ico 1 1` produces $(1_1, 1_1, 1_1) \in \mathcal{T}_{1,2}(1, 3)$ of part-size sum $3$.
  - `Papers.arxiv_2607_27753.yangMidReplacementPartition` and `Papers.arxiv_2607_27753.yangMidBlockSet` (`Papers/arxiv_2607_27753/BeckSecondZero.lean`) use `Finset.Ico (a + 1) b` throughout, yielding `carryChainRun_eq_of_yangMidReplacement`, `second_beck_identity_zero`, and `second_beck_identity`.

## Source & Attribution

- **Title**: *Franklin's identity for $n$-color partitions and companion Beck-type identities*
- **Author(s)**: Cristina Ballantine, Roberto Tauraso
- **Copyright**: Copyright © 2026 Cristina Ballantine, Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27753 (`arXiv:2607.27753v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

All compiled definitions, generating-function identities, analytic proofs, bijective proofs, remarks, and numerical checks in `n_color_Ballantine_Tauraso.tex` (`arXiv:2607.27753v1`) are formalized under standard Lean axioms on the canonical colored-partition carrier `Combinatorics.ColoredPartition id m` (from `PaperLib.Combinatorics.Enumerative.ColoredPartition`) and geometric formal power series units (from `TauCeti.RingTheory.PowerSeries.Geometric`):

1. **Definitions, Plane-Partition Equinumerosity, and Initial Counts (Section 1)**:
   - $n$-color parts (`IsNColorPart`, 1-based subscript `partSubscript`), joint divisibility `IsBothDivisibleBy r p`, scaling `scalePart` / `unscalePart`, statistics `numDistinctParts` ($\bar{\ell}$), `numDivisibleParts`, `numRepeatedParts`, `numMidMultiplicityParts`, and the families $\mathcal{O}_{j,r}(m)$ (`nColorDivisibleSet`), $\mathcal{D}_{j,r}(m)$ (`nColorRepeatedSet`), their trivariate refinements, and $T_{j,r}(m)$ (`nColorMidMultiplicityTotal`).
   - Equinumerosity with plane partitions (`card_nColorPartition_eq_natCard_planePartition`), the real generating-function product (`tsum_real_card_nColorPartition_eq_tprod`), OEIS A000219 counts for $0 \le m \le 6$ (`nColorPartition_initial_counts`), and explicit enumeration for $m = 3$ (`nColorPartitions_three_enumeration`).
2. **$n$-Color Franklin Identity (Section 2, Theorem 2.1 / Equation (2), and the unsectioned Remark 1 immediately following Theorem 2.1)**:
   - Analytic proof via trivariate formal power series $\mathcal{O}_r(z, w, q)$ and $\mathcal{D}_r(z, w, q)$, their Euler product expansions (`hasProd_nColorDivisibleTrivSeries`, `hasProd_nColorRepeatedTrivSeries`), and specialization at $z = 1$ (`card_nColorDivisibleSet_eq_card_nColorRepeatedSet_analytic`).
   - Combinatorial proof via the Glaisher-type bijection $\varphi_0 : \mathcal{O}_{0,r}(m) \simeq \mathcal{D}_{0,r}(m)$ (`nColorFranklinZeroEquiv`), the scaling equivalence $\psi : \mathcal{A}_{j,r}(s) \simeq \mathcal{B}_{j,r}(s)$ (`pureDivisibleEquiv`), and the full bijection $\varphi_j : \mathcal{O}_{j,r}(m) \simeq \mathcal{D}_{j,r}(m)$ (`nColorFranklinEquiv`, `card_nColorDivisibleSet_eq_card_nColorRepeatedSet`), together with the $(j, r) = (0, 2)$ specialization noted in Remark 1 (the sole, unsectioned remark in Section 2 immediately after Theorem 2.1, formalized as `card_nColorDivisibleSet_zero_two`).
3. **First $n$-Color Beck-Type Identity (Section 3, Theorem 3.1 / Equation (3))**:
   - Analytic proof via coefficientwise logarithmic differentiation at $z = 1$ (Equation (4)) and $w$-differentiation of $\mathcal{O}_r(1, w, q)$ (Equation (5)) (`first_beck_identity_int_analytic`, `first_beck_identity_analytic`).
   - Combinatorial proof for $j = 0$ via base-$r$ digit sums (`baseDigitSum`) and Yang's replacement blocks (`yangDivisibleBlockSet`, `first_beck_identity_zero`), and for general $j \ge 0$ via $\mathcal{A}_{j,r}(s)$-fiber decompositions (Equations (6)–(9); `first_beck_identity_int`, `first_beck_identity`). Two minor intermediate reindexing typos in the source proof (Equations (8) and (9), and line 274) are counterexampled (`unrepaired_bjr3_bjr4_counterexample`) and repaired cleanly; see `## Formalization Notes`.
4. **Second $n$-Color Beck-Type Identity (Section 4, Theorem 4.1 / Equation (10))**:
   - Analytic proof via trivariate generating series $\widetilde{\mathcal{O}}_r(z, w, q)$, $\widetilde{\mathcal{D}}_r(z, w, q)$, and $\mathcal{T}_r(z, w, q)$, Euler products, $z = 1$ equivalence (Equation (11)), and logarithmic differentiation (Equations (12)–(13); `second_beck_identity_analytic`).
   - Combinatorial proof for $j = 0$ via primitive $r$-free core fibers (`rCoreFiber`), Yang-type mid-multiplicity replacement blocks (`yangMidBlockSet`), and the carry-chain inverse algorithm (`carryChainRun`, `second_beck_identity_zero`), extended to general $j \ge 0$ via $\bar{g}(\lambda)$ (`numNonMultipleRepeatedParts`) and $\mathcal{B}_{j,r}(s)$-augmented fibers (Equations (14)–(16); `second_beck_identity`). The closed-interval typo `[t_s + 1, t_{s+1}]` on line 394 is counterexampled (`unrepaired_tau_closed_interval_counterexample`) and repaired via the half-open interval `[t_s + 1, t_{s+1})`; see `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2607_27753.lean`: Top-level re-export umbrella for all 11 modules.
- `Papers/arxiv_2607_27753/Defs.lean`: $n$-color part operations, statistics, partition families, plane-partition bridge, Euler–MacMahon identity, and $m \le 6$ counts.
- `Papers/arxiv_2607_27753/GeneratingSeries.lean`: Geometric power-series units, finite/infinite part-multiplicative Euler products, and algebraic/real logarithmic differentiation.
- `Papers/arxiv_2607_27753/AnalyticFranklin.lean`: Trivariate series $\mathcal{O}_r, \mathcal{D}_r$ and analytic proof of Theorem 2.1.
- `Papers/arxiv_2607_27753/AnalyticBeckFirst.lean`: Logarithmic differentiation proof of Theorem 3.1.
- `Papers/arxiv_2607_27753/AnalyticBeckSecond.lean`: Trivariate series $\widetilde{\mathcal{O}}_r, \widetilde{\mathcal{D}}_r, \mathcal{T}_r$ and analytic proof of Theorem 4.1.
- `Papers/arxiv_2607_27753/GlaisherBijection.lean`: $r$-adic core/valuation, base-$r$ digit sums, Glaisher bijection $\varphi_0$, and Remark 1 (Section 2, unsectioned).
- `Papers/arxiv_2607_27753/FranklinBijection.lean`: Pure families $\mathcal{A}_{j,r}(s), \mathcal{B}_{j,r}(s)$, scaling $\psi$, splittings, and combinatorial proof of Theorem 2.1.
- `Papers/arxiv_2607_27753/BeckFirstZero.lean`: Case $j = 0$ combinatorial proof of Theorem 3.1 via Yang's replacement blocks.
- `Papers/arxiv_2607_27753/BeckFirst.lean`: General $j \ge 0$ combinatorial proof of Theorem 3.1, Equations (8)–(9) counterexample, and benchmarks.
- `Papers/arxiv_2607_27753/BeckSecondZero.lean`: Case $j = 0$ combinatorial proof of Theorem 4.1 via carry-chain blocks and line 394 counterexample.
- `Papers/arxiv_2607_27753/BeckSecond.lean`: General $j \ge 0$ combinatorial proof of Theorem 4.1 and benchmarks.
