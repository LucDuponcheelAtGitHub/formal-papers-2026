# Series for $1/\pi$ arising from Cauchy product (`arXiv:2604.03327v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following three series identities stated in Section 5 (`arXiv:2604.03327v2`) contain numerical misprints in their right-hand side constants $\alpha$. Quantitative disproofs, rigorous high-precision rational enclosures, and repaired hypergeometric reductions/equivalences are formalized in `Papers/arxiv_2604_03327/Errata.lean`.

1. **Section 5, p. 4 (unnumbered display following Eq. (5.1)) and Table 1, Col 2, Row 2 (`a = 16854, b = 985, q = -1/250000`)**:
   - **Printed statement (`arXiv:2604.03327v2`)**:
     $$\sum_{n=0}^\infty \frac{16854n + 985}{(-250000)^n}\sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k} = \frac{750000\sqrt{267}}{7921\pi}.$$
   - **Note**: In Eq. (5.1), Z.-W. Sun's constant is written as $\frac{4500000}{89\sqrt{267}\pi} = \frac{1500000\sqrt{267}}{7921\pi}$, whereas the author's replacement formula in the unnumbered display following Eq. (5.1) (Section 5, p. 4) and in Table 1, Col 2, Row 2 drops a factor of $2$ ($\frac{750000\sqrt{267}}{7921\pi} < 540$, while the true value is $\frac{1500000\sqrt{267}}{7921\pi} \approx 984.95639$).
   - **Lean formalization**: `Papers.arxiv_2604_03327.erratum_row7_disproof` (disproof), `Papers.arxiv_2604_03327.erratum_row7_enclosure` ($984.95 < \text{sum} < 984.96$), and `Papers.arxiv_2604_03327.erratum_row7_repaired_iff` (equivalence between the amended identity with $\alpha = \frac{1500000\sqrt{267}}{7921}$ and Guillera's Table 3 evaluation $\sum_{k=0}^\infty (14151k+827)(-1/250000)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} = \frac{1500\sqrt{3}}{\pi}$).

2. **Section 5, Table 1, Col 1, Row 3 (`a = 17, b = 1, q = -1/16`)**:
   - **Printed statement (`arXiv:2604.03327v2`)**:
     $$\sum_{n=0}^\infty \frac{17n + 1}{(-16)^n}\sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k} = \frac{16\sqrt{51}}{17\pi}.$$
   - **Note**: The series sum lies strictly between $0.35$ and $0.39$ (its numerical value is approximately $0.372917$), whereas the printed right-hand side satisfies $\frac{16\sqrt{51}}{17\pi} > \frac{28}{17} > 1$. Moreover, reducing the series via `generalSeriesTerm_tsum_eq_pochhammer` produces numerator $34k + 1$ rather than Guillera's singular-value ratio $51k + 7$ (the parameters $(a, b, q) = (17, 1, -1/16)$ belong to a different binomial family $(x, y) \ne (1/3, 1/6)$ in Sun's list).
   - **Lean formalization**: `Papers.arxiv_2604_03327.erratum_row3_disproof` (disproof), `Papers.arxiv_2604_03327.erratum_row3_enclosure` ($35/100 < \text{sum} < 39/100$), and `Papers.arxiv_2604_03327.erratum_row3_reduction` (exact reduction to $\frac{34}{17\sqrt{17}} \sum_{k=0}^\infty \text{pochhammerSeriesTerm}\ 34\ 1\ (-1/16)\ k$).

3. **Section 5, Table 1, Col 2, Row 4 (`a = 363, b = 38, q = 4/125`)**:
   - **Printed statement (`arXiv:2604.03327v2`)**:
     $$\sum_{n=0}^\infty \frac{363n + 38}{125^n / 4^n}\sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k} = \frac{17\sqrt{15}}{2\pi}.$$
   - **Note**: Every summand for $n \ge 0$ is nonnegative and the partial sum up to $n = 2$ exceeds $46.2$ (the true value is $\frac{75\sqrt{15}}{2\pi} \approx 46.23033$), whereas the printed right-hand side satisfies $\frac{17\sqrt{15}}{2\pi} < 12$.
   - **Lean formalization**: `Papers.arxiv_2604_03327.erratum_row9_disproof` (disproof), `Papers.arxiv_2604_03327.erratum_row9_enclosure` ($46.2 < \text{sum} < 47$), and `Papers.arxiv_2604_03327.erratum_row9_repaired_iff` (equivalence between the amended identity with $\alpha = \frac{75\sqrt{15}}{2}$ and Guillera's Table 3 evaluation $\sum_{k=0}^\infty (33k+4)(4/125)^k \frac{(1/2)_k(1/3)_k(2/3)_k}{k!^3} = \frac{15\sqrt{3}}{2\pi}$).

## Source & Attribution

- **Title**: *Series for $1/\pi$ arising from Cauchy product*
- **Author(s)**: Roman Le Lan
- **Copyright**: Copyright © 2026 Roman Le Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.03327 (`arXiv:2604.03327v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Roman Le Lan, *Series for $1/\pi$ arising from Cauchy product* (`arXiv:2604.03327v2`), isolated inside `namespace Papers.arxiv_2604_03327` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`):

- **Unconditionally proved main results**:
  - **Lemma 1** (Section 2, containing Eq. (2.1)): the Zeilberger telescoping recurrence and closed form Eq. (2.1), $108^n \sum_{k=0}^n \binom{-1/3}{k}\binom{-1/6}{k}\binom{-1/3}{n-k}\binom{-1/6}{n-k} = \binom{2n}{n}^2 \binom{3n}{n}$.
  - **Lemma 2** (Section 2, containing Eq. (2.2)): Guillera's Ramanujan-type series Eq. (2.2), $\sum_{k=0}^\infty \left(\frac{6k}{3\sqrt{3}} + \frac{1}{3\sqrt{3}}\right) \frac{(1/2)_k (1/3)_k (2/3)_k}{2^k k!^3} = \frac{1}{\pi}$, proved unconditionally via the Wronskian of ${}_2F_1(\tfrac{1}{3}, \tfrac{2}{3}; 1; w)$, Gauss's quadratic transformation, Ramanujan's cubic transformation, and Landen's quadratic transformation at the singular modulus $k_6 = (2 - \sqrt{3})(\sqrt{3} - \sqrt{2})$.
  - **Theorem 1** (Section 1, Eq. (1.1), & Section 3): evaluation of Z.-W. Sun's conjectured series
    $$\sum_{n=0}^\infty \frac{3n - 1}{2^n}\sum_{k=0}^n \binom{-1/3}{k}\binom{-2/3}{n-k}\binom{-1/6}{k}\binom{-5/6}{n-k} = \frac{3\sqrt{6}}{2\pi}$$
    via the Cauchy product decomposition of $P(z)$ (Eq. (3.1)), Euler's hypergeometric transformation, Lemma 1 (Eq. (2.1)) giving Eq. (3.2), the differential operator $(-1 + 3z\frac{d}{dz})\big|_{z=1/2}$, and Lemma 2 (Eq. (2.2)).
  - **Theorem 2** (Section 1, Eqs. (1.2) and (1.3), & Section 4): Zeilberger's three-term recurrence for $a_n = 2^{-n} c_n$, the vanishing telescoping identity $\sum_{n=0}^\infty (36n^3 - 108n^2 - 53n - 9) a_n = 0$, and the two cubic-numerator Ramanujan-type evaluations
    $$\sum_{n=0}^\infty \frac{9n^3 - 27n^2 - 14n - 2}{2^n} c_n = -\frac{3\sqrt{6}}{8\pi}, \qquad \sum_{n=0}^\infty \frac{18n^3 - 54n^2 - 25n - 5}{2^n} c_n = \frac{3\sqrt{6}}{4\pi}.$$
- **Open conjecture & Table 1 series (Sections 1 & 5)**:
  - **Conjecture 1** (Z.-W. Sun's supercongruence conjecture modulo $p^2$, Section 1) is stated as the named `Prop` predicate `SunSupercongruenceConjecture` (the paper itself notes it does not prove this conjecture).
  - For the additional series of the form Eq. (1.4) tabulated in Table 1 (stated in the paper without proof by citing Guillera's Table 3 ${}_3F_2(\tfrac{1}{2}, \tfrac{1}{3}, \tfrac{2}{3}; 1, 1; q)$ identities), `Papers/arxiv_2604_03327/TableOne.lean` proves unconditionally the general Cauchy-product reduction `generalSeriesTerm_hasSum_pochhammer` / `generalSeriesTerm_tsum_eq_pochhammer` for all $|q| < 1$ and instantiates it on all five valid Table 1 entries (`table1_*_reduction`, `table1_*_iff`), establishing that each Table 1 identity holds if and only if the corresponding Guillera Table 3 evaluation holds (the higher-degree modular equations underlying those remaining Table 3 evaluations are omitted rather than assumed as axioms or callback hypotheses).
  - Three entries in Section 5 (the unnumbered display following Eq. (5.1) / Table 1, Col 2, Row 2; Table 1, Col 1, Row 3; and Table 1, Col 2, Row 4) have misprinted constants $\alpha$; quantitative disproofs, high-precision enclosures, and repaired hypergeometric equivalences are formalized in `Papers/arxiv_2604_03327/Errata.lean` (see `## Formalization Notes`).

## Section-to-Module Mapping

| Paper Reference (`arXiv:2604.03327v2`) | Lean File | Key Declarations (`Papers.arxiv_2604_03327.*`) |
| --- | --- | --- |
| Section 1, Eq. (1.1) & Eq. (1.4) | `Papers/arxiv_2604_03327/Defs.lean` | `innerBinomCoeff`, `generalSeriesTerm`, `summable_generalSeriesTerm` |
| Section 1, Conjecture 1 (Z.-W. Sun) | `Papers/arxiv_2604_03327/Defs.lean` | `SunSupercongruenceConjecture`, `sunSupercongruenceConjecture_iff` |
| Section 2, Lemma 1 (Eq. (2.1)) | `Papers/arxiv_2604_03327/LemmaOne.lean` | `zeilberger_recurrence_lemma_one`, `lemma_one`, `lemma_one_real`, `central_binom_div_108_pow_eq_pochhammer` |
| Section 2, Hypergeometric transformations (supporting Lemma 2) | `Papers/arxiv_2604_03327/HypergeomTransformations.lean` | `ode_ratio_const_of_integrating_factor`, `gauss_quadratic_transform_one_sixth_one_third`, `ramanujan_cubic_transform`, `landen_quadratic_transform` |
| Section 2, Lemma 2 (Eq. (2.2)) | `Papers/arxiv_2604_03327/GuilleraEvaluation.lean` | `hypergeom_one_sixth_one_third_half_identity`, `guillera_ramanujan_series`, `guillera_ramanujan_tsum` |
| Section 3, Theorem 1 (Eqs. (1.1), (3.1), (3.2)) | `Papers/arxiv_2604_03327/MainTheorems.lean` | `generatingSeriesP_eq_cauchy_product`, `generatingSeriesP_eq_rpow_mul_hypergeom_sq`, `generatingSeriesP_eq_central_binom`, `diff_op_generatingSeriesP_half`, `theorem_one_hasSum`, `theorem_one` |
| Section 4, Theorem 2 (Eqs. (1.2), (1.3)) | `Papers/arxiv_2604_03327/MainTheorems.lean` | `seqA_recurrence`, `seqA_cubic_sum_hasSum`, `seqA_cubic_sum_eq_zero`, `theorem_two_one_hasSum`, `theorem_two_one`, `theorem_two_two_hasSum`, `theorem_two_two` |
| Section 1, Eq. (1.4) & Table 1 (five valid entries) | `Papers/arxiv_2604_03327/TableOne.lean` | `pochhammerSeriesTerm`, `generalSeriesTerm_hasSum_pochhammer`, `generalSeriesTerm_tsum_eq_pochhammer`, `table1_col1_row2_iff`, `table1_col1_row4_iff`, `table1_col1_row5_iff`, `table1_col2_row1_iff`, `table1_col2_row3_iff` |
| Section 5 (display following Eq. (5.1)) & Table 1 (Col 1 Row 3, Col 2 Row 2, Col 2 Row 4) | `Papers/arxiv_2604_03327/Errata.lean` | `erratum_row7_disproof`, `erratum_row7_enclosure`, `erratum_row7_repaired_iff`, `erratum_row3_disproof`, `erratum_row3_enclosure`, `erratum_row3_reduction`, `erratum_row9_disproof`, `erratum_row9_enclosure`, `erratum_row9_repaired_iff` |
| Barrel export | `Papers/arxiv_2604_03327.lean` | Re-exports all modules above |
