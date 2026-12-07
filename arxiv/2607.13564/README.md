# Manipulation Testing Based on Benford's Law for Discrete Scores

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Roy Cerqueti and Marco Ventura, *"Manipulation testing based on Benford's Law for discrete scores"*.

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing the compiled LaTeX
source `main_V9.tex` of Roy Cerqueti and Marco Ventura,
*"Manipulation testing based on Benford's Law for discrete scores"* (`arXiv:2607.13564v1`,
lines 1–810 ending at `\end{document}`, excluding `%`-comments and `\begin{comment}` blocks).
Every discrepancy is accompanied by a compiling counterexample and an amended theorem in
`Papers/arxiv_2607_13564/Errata.lean`.

---

### 1. Score-Weighted vs. Unit-Count Empirical Histograms (Eqs. (8)–(10))

- **Compiled source location (`arXiv:2607.13564v1`)**: `main_V9.tex`,
  Section 3.1 (`sec:BW`), lines 234–261, Equations (8), (9), and (10) (`eq:Btilde` and `R_n`).
- **Note**: For a finite sample $\mathcal{R} = \{r_1, \dots, r_K\}$, Equation (8) defines the
  empirical histogram weights by
  $$\tilde{B}_{n,j}^{(\pm)} = \frac{1}{R_n} \sum_{k=1}^K r_k \mathbf{1}(r_k \in [a, b)), \qquad
  R_n = \sum_{k=1}^K r_k \mathbf{1}(r_k \in I_n),$$
  while describing $\tilde{B}_{n,j}^{(\pm)}$ in prose (line 261) as *"the share of data points in
  the interval $[a,b)$"* and treating $\tilde{B}_{n,\cdot}^{(\pm)}$ as probability distributions
  in the MAD calculation. Because each indicator is multiplied by the score value $r_k$ instead of
  $1$:
  1. Even when all scores are strictly positive, Eq. (8) computes score-value shares
     rather than observation-count shares (e.g., on $r = (1, 3)$ over $[0, 4)$ split at $2$, the
     observation share in $[0, 2)$ is $1/2$, whereas Eq. (8) yields $1/4$).
  2. When scores take mixed signs below a cutoff $C > 0$ (or centered around $C = 0$), individual
     terms $r_k$ and the denominator $R_n$ can be negative or zero. For example, with $C = 1$,
     window $[-4, 1)$ split at $0$, and sample $r = (-3, 1/2, 1/2)$, one obtains $R_1 = -2 < 0$,
     yielding bin weights $3/2 > 1$ on $[-4, 0)$ and $-1/2 < 0$ on $[0, 1)$, violating
     nonnegativity (`IsProbDist`).
  3. Additionally, line 255 in Eq. (10) writes $(X_{n-1,1}^{(-)}, C)$ (open on the left)
     instead of $[X_{n-1,1}^{(-)}, C)$ (closed on the left, as in Eqs. (4), (5), (6), and (7)).
- **Formalization & repair (`Papers/arxiv_2607_13564/Errata.lean`)**:
  - Counterexamples: `Papers.arxiv_2607_13564.erratum1_positive_score_mismatch` and
    `Papers.arxiv_2607_13564.erratum1_negative_bin_weight_violation` (for
    `Papers.arxiv_2607_13564.literalScoreWeightedBinShare`).
  - Amended statement: Replacing $r_k$ with unit observation counts $1$
    (`Papers.arxiv_2607_13564.rightSideBinShares` and `Papers.arxiv_2607_13564.leftSideBinShares`
    applied to `Papers.arxiv_2607_13564.DiscreteScoreDist.ofSample r`) yields valid probability
    distributions on $\mathrm{Fin}\,9$
    (`Papers.arxiv_2607_13564.erratum1_repaired_unit_count_isProbDist`).

---

### 2. Normalized Thresholds $\tilde{X}_j^{(\pm)}$ Claimed to Be Probabilities (Section 4.1)

- **Compiled source location (`arXiv:2607.13564v1`)**: `main_V9.tex`,
  Section 4.1 (`sec:method1`), lines 350–355.
- **Note**: After defining $\Gamma = \max\{C - X_9^{(-)}, X_9^{(+)} - C\}$ and setting
  $$\tilde{X}_j^{(-)} = \frac{C - X_j^{(-)}}{\Gamma}, \qquad
  \tilde{X}_j^{(+)} = \frac{X_j^{(+)} - C}{\Gamma} \qquad (j = 1, \dots, 9),$$
  the text states (line 354): *"Now, the thresholds $\tilde{X}^{(-)}$'s and $\tilde{X}^{(+)}$'s
  are probabilities that are collected into two sets, $\tilde{\mathcal{X}}^{(-)}$ and
  $\tilde{\mathcal{X}}^{(+)}$, respectively."* Because the thresholds are strictly ordered away from
  $C$ ($0 < \tilde{X}_1^{(\pm)} < \dots < \tilde{X}_9^{(\pm)} \le 1$) and at least one side attains
  $\tilde{X}_9^{(\pm)} = 1$, their sum strictly exceeds $1$ on at least one side (and on both sides
  whenever $C - X_9^{(-)} = X_9^{(+)} - C$; for uniform spacing, the sum is $5$). Thus
  $\tilde{X}_j^{(\pm)}$ are cumulative rescaled distances rather than probability masses.
- **Formalization & repair (`Papers/arxiv_2607_13564/Errata.lean`)**:
  - Counterexample / impossibility theorem: `Papers.arxiv_2607_13564.erratum2_normThresh_not_isProbDist`.
  - Amended statement: The successive first differences $\Delta \tilde{X}_j^{(\pm)} =
    \tilde{X}_j^{(\pm)} - \tilde{X}_{j-1}^{(\pm)}$ ($\tilde{X}_0^{(\pm)} := 0$, formalized as
    `Papers.arxiv_2607_13564.normLeftIncrements` and `Papers.arxiv_2607_13564.normRightIncrements`)
    are strictly positive, sum to $\tilde{X}_9^{(\pm)} \le 1$, and form a valid probability
    distribution on the $\Gamma$-attaining side
    (`Papers.arxiv_2607_13564.erratum2_repaired_increments_isProbDist`).

---

### 3. Reflected Left-Side Intervals and Full-Tail Normalizer (Eq. (16))

- **Compiled source location (`arXiv:2607.13564v1`)**: `main_V9.tex`,
  Section 4.2 (`sec:method2`), lines 373–390, Equations (15) and (16) (`eq:prop+` and `eq:prop-`).
- **Discrepancies**:
  1. **Right-endpoint typo in Eq. (16) (line 386)**: For $j = 2, \dots, 9$, the left
     reflected interval is written $(Y_j^{(-)}, Y_{j-1}^{(+)})$ instead of $(Y_j^{(-)},
     Y_{j-1}^{(-)})$. Because $Y_j^{(-)} < C < Y_{j-1}^{(+)}$, every interval $[Y_j^{(-)},
     Y_{j-1}^{(+)})$ straddles the cutoff $C$ and overlaps $[Y_1^{(-)}, C)$, causing the normalized
     weights to sum strictly above $9$ on `Papers.arxiv_2607_13564.symmetricBenfordEighteenDist`.
  2. **Full half-line normalizer Eq. (3) (line 389)**: Equations (15) and (16) divide bin masses
     over $[C, Y_9^{(+)})$ and $[Y_9^{(-)}, C)$ by the unbounded half-line mass $\gamma = \gamma_1$
     from Eq. (3) (`Papers.arxiv_2607_13564.literalGamma1Plus` /
     `Papers.arxiv_2607_13564.literalGamma1Minus`) rather than the active reflected window mass on
     $[C, Y_9^{(+)})$ (resp. $[Y_9^{(-)}, C)$). Whenever any positive probability mass lies outside
     $[Y_9^{(-)}, Y_9^{(+)})$ (which occurs whenever the optimal bandwidth iteration satisfies
     $n_\alpha^\star \ge 2$), the nine bin probabilities sum to
     $\mathbb{P}(C \le R_i < Y_9^{(+)}) / \gamma_1^{(+)} < 1$ (e.g. $B_1 < 1$ on
     `Papers.arxiv_2607_13564.hierarchicalBenfordDist`).
- **Formalization & repair (`Papers/arxiv_2607_13564/Errata.lean`)**:
  - Counterexamples: `Papers.arxiv_2607_13564.erratum3a_wrong_endpoint_sum_gt_nine` (for
    `Papers.arxiv_2607_13564.literalReflectedLeftProbs`),
    `Papers.arxiv_2607_13564.erratum3b_full_tail_normalizer_lt_one`, and
    `Papers.arxiv_2607_13564.erratum3b_concrete_full_tail_witness` (for
    `Papers.arxiv_2607_13564.literalFullTailReflectedRightProbs`).
  - Amended statement: Using contiguous left intervals $[Y_j^{(-)}, Y_{j-1}^{(-)})$ and active
    window normalizers (`Papers.arxiv_2607_13564.reflectedRightProbs` and
    `Papers.arxiv_2607_13564.reflectedLeftProbs`) guarantees `IsProbDist`
    (`Papers.arxiv_2607_13564.erratum3_repaired_isProbDist`).

---

### 4. Bandwidth Index Subscript (Eq. (11)) and Cutoff-Atom Convention (Eqs. (2) and (3))

- **Compiled source location (`arXiv:2607.13564v1`)**: `main_V9.tex`,
  Section 3.1 (`sec:BW`), lines 268–272 (Eq. (11), `nstar`) and lines 143, 150–165 (Eqs. (2)
  and (3), `eq:prop1` and `eq:propgamma1`).
- **Discrepancies**:
  1. **Off-by-one subscript in Eq. (11) (line 270)**: Equation (11) writes
     $$n_\alpha^\star = \sup\left\{n = 1, \dots, N : MAD_{n-1}^{(-)} < \alpha \text{ and }
     MAD_{n-1}^{(+)} < \alpha \right\},$$
     which references an undefined iterate $n - 1 = 0$ at $n = 1$ and shifts the selected index
     upward by $1$ relative to Section 6. On Table 3 (Meyersson 2014, where
     $\mathrm{MAD}_4^{(+)} = 0.0059 < 0.006$ and $\mathrm{MAD}_5^{(+)} = 0.0114 \ge 0.006$), the
     literal formula selects $n = 5$ rather than the paper's reported $n_\alpha^\star = 4$ (line
     747); on Table 4 (Londoño Vélez et al. 2020), it selects $n = 7$ rather than
     $n_\alpha^\star = 6$ (line 771).
  2. **Cutoff atom $f(C)$ boundary mismatch (lines 143 vs. 150–165)**: Equation (3) sums over
     $g^{(-)}(R_i) = \{x \in g(R_i) : x \le C\}$ and $g^{(+)}(R_i) = \{x \in g(R_i): x > C\}$,
     whereas Eq. (2) partitions the real line into half-open bins $[a, b)$ whose unions are
     $(-\infty, C)$ on the left and $[C, +\infty)$ on the right. Whenever a discrete score places
     positive mass $f(C) > 0$ at the cutoff $C$, the left bin sum equals $\gamma_1^{(-)} - f(C)$
     and the right bin sum equals $\gamma_1^{(+)} + f(C)$.
- **Formalization & repair (`Papers/arxiv_2607_13564/Errata.lean`)**:
  - Counterexamples: `Papers.arxiv_2607_13564.erratum4a_nstar_off_by_one_shift` (for
    `Papers.arxiv_2607_13564.literalOptimalBandwidthIndex`),
    `Papers.arxiv_2607_13564.erratum4b_cutoff_atom_mass_mismatch`, and
    `Papers.arxiv_2607_13564.erratum4b_concrete_cutoff_atom_witness`.
  - Amended definitions: `Papers.arxiv_2607_13564.optimalBandwidthIndex` tests
    $\mathrm{MAD}_n^{(-)} < \alpha$ and $\mathrm{MAD}_n^{(+)} < \alpha$ directly over
    $n \in \{1, \dots, N\}$, and `Papers.arxiv_2607_13564.DiscreteScoreDist.leftHalfMass` /
    `Papers.arxiv_2607_13564.DiscreteScoreDist.rightHalfMass` partition mass consistently across
    $(-\infty, C)$ and $[C, +\infty)$.

## Source & Attribution

- **Title**: Manipulation testing based on Benford's Law for discrete scores
- **Authors**: Roy Cerqueti, Marco Ventura
- **Copyright**: Copyright © 2026 Roy Cerqueti, Marco Ventura (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2607.13564](https://arxiv.org/abs/2607.13564) (`arXiv:2607.13564v1`, submitted 2026-07-15, updated 2026-07-16; no separate DOI supplied in preprint metadata)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work and this formalization are provided "as is", without warranty of any kind, express or implied (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2607_13564/`, `Papers/arxiv_2607_13564.lean`, and `README.md`) is an AI-generated Lean 4 formalization adapted from `arXiv:2607.13564v1` (`main_V9.tex`), translating the mathematical definitions, bandwidth-selection procedure, asymmetry tests, shifted-cutoff unimodal dominance theorems, empirical table verifications, and statement-discrepancy repairs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Scope boundary**: Stochastic Monte Carlo experiments ($Q = 1{,}000$ pseudo-random standard normal draws in Section 5) and raw microdata loading for external datasets in Section 6 are computational/empirical steps outside deterministic deductive proof. All mathematical definitions, nested Benford quantile partition properties, bandwidth selection rules, Method 1 and Method 2 asymmetry tests, continuous and discrete shifted-cutoff unimodal dominance theorems, Footnote 1 point-mass bound, finite-sample $\sqrt{M}$ rescaling equivalence, empirical benchmark table verifications (Tables 3 and 4 of the preprint), concrete $18$-point symmetric and manipulated discrete score models, and formal counterexamples/repairs for source statement discrepancies are formalized and machine-checked in Lean 4 under standard Lean axioms.
- **Authoritative compiled source**: `main_V9.tex` (`arXiv:2607.13564v1`, lines 1–810 ending at `\end{document}`, excluding `%`-comments and `\begin{comment}` blocks).

## Module Map & Source Correspondence

| Module / Document | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2607_13564.lean](Papers/arxiv_2607_13564/) | Umbrella | Exports all paper modules and documents source correspondence |
| [BenfordDistribution.lean](Papers/arxiv_2607_13564/BenfordDistribution.lean) | Section 2 (Eq. (1)) | `Papers.arxiv_2607_13564.IsProbDist`, `Papers.arxiv_2607_13564.benfordFirstDigit`, `Papers.arxiv_2607_13564.benfordMAD`, unit-sum & monotonicity properties, point-mass MAD identity, and rational bounds for $B_1$, $B_9$, and Footnote 1 |
| [BenfordBandwidth.lean](Papers/arxiv_2607_13564/BenfordBandwidth.lean) | Section 3.1 (Eqs. (2)–(11), Figure 1) | `Papers.arxiv_2607_13564.DiscreteScoreDist`, Borel & empirical probability measure bridges, cutoff support split, $9$-bin Benford quantile hierarchy (`Papers.arxiv_2607_13564.BenfordBandwidthHierarchy`), strict window shrinking, geometric decay $\gamma_{k+1}^{(\pm)} = B_1^k \gamma_1^{(\pm)}$, unit-count side histograms, `Papers.arxiv_2607_13564.optimalBandwidthIndex`, and `Papers.arxiv_2607_13564.optimalBandwidthIndex_eq_of_hierarchy` |
| [AsymmetryTests.lean](Papers/arxiv_2607_13564/AsymmetryTests.lean) | Sections 4.1, 4.2 & 5 (Eqs. (12)–(14), (15)–(17), Footnote 1) | `Papers.arxiv_2607_13564.IsThresholdSymmetric`, `Papers.arxiv_2607_13564.thresholdDist` ($D < 1/3$ bound and zero characterization), reflected thresholds & distributions (`Papers.arxiv_2607_13564.reflectedRightProbs`, `Papers.arxiv_2607_13564.reflectedLeftProbs`), `Papers.arxiv_2607_13564.method2MadPlus`, `Papers.arxiv_2607_13564.method2MadMinus`, partial symmetry predicates, unified consistency theorem `Papers.arxiv_2607_13564.method1_and_method2_of_symmetric`, continuous & discrete shifted-cutoff unimodal dominance, Footnote 1 point-mass collapse (`Papers.arxiv_2607_13564.reflectedLeftProbs_eq_piSingle_zero`, `Papers.arxiv_2607_13564.footnote_one_point_mass_mad`), and `Papers.arxiv_2607_13564.canoScaledMAD` |
| [EmpiricalApplications.lean](Papers/arxiv_2607_13564/EmpiricalApplications.lean) | Section 6 (Tables 3 & 4) & $18$-point models | Bandwidth selection and two-sided nonconformity asymmetry verifications for Meyersson (2014, $n_\alpha^\star = 4$) and Londoño Vélez et al. (2020, $n_\alpha^\star = 6$), general point-mass builder `Papers.arxiv_2607_13564.weightedPointDist`, and concrete $18$-point symmetric (`Papers.arxiv_2607_13564.symmetricBenfordEighteenDist`, `Papers.arxiv_2607_13564.symmHierarchy1`, shifted-cutoff dominance & Footnote 1 witnesses) and manipulated (`Papers.arxiv_2607_13564.manipulatedBenfordEighteenDist`) models |
| [HierarchicalModels.lean](Papers/arxiv_2607_13564/HierarchicalModels.lean) | Section 3.1 (Eqs. (4), (6)) & Section 4.2 | Concrete $2$-level self-similar $34$-point symmetric Benford distribution (`Papers.arxiv_2607_13564.hierarchicalBenfordDist`), $N = 2$ `BenfordBandwidthHierarchy` (`Papers.arxiv_2607_13564.hierarchicalBenfordHierarchy2`), active window shrinking $[-10, 10) \supsetneq [-1, 1)$, geometric decay $\gamma_2^{(\pm)} = \frac{1}{2} B_1$, and `optimalBandwidthIndex 2 ... = some 2` |
| [Errata.lean](Papers/arxiv_2607_13564/Errata.lean) & `## Formalization Notes` | Sections 3.1, 4.1, 4.2 | Formal counterexamples and amended theorems for score-weighted histograms (Eq. (8)), cumulative normalized thresholds (Section 4.1), reflected left endpoints & full-tail normalizer (Eq. (16)), off-by-one subscript (Eq. (11)), and cutoff-atom boundary convention (Eq. (3)) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2607_13564
```
