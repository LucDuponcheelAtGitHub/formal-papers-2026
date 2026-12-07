# Formalization of `arXiv:2602.06758v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The infimum values of three probability functions for the Laplace
distribution and the student's $t$ distribution* by Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang, and
Mu-Xuan Li (`arXiv:2602.06758v1`, manuscript dated 2026-02-06).

All formalized definitions, lemmas, theorems, finite-minimum reductions, and counterexamples hold
unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s and zero custom axioms, inside `namespace Papers.arxiv_2602_06758`.

## Source & Attribution

- **Title**: *The infimum values of three probability functions for the Laplace distribution and the student's $t$ distribution*
- **Author(s)**: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang, Mu-Xuan Li
- **Copyright**: Copyright © 2026 Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang, Mu-Xuan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06758v1 (`arXiv:2602.06758v1`, manuscript dated 2026-02-06); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Notes

- **Canonical distribution carriers**: Formalized directly on the canonical probability measures
  `TauCeti.Probability.laplaceMeasure`, `TauCeti.Probability.studentTMeasure`, and
  `ProbabilityTheory.gaussianReal`, together with Mathlib's `ProbabilityTheory.cdf`,
  `ProbabilityTheory.variance`, `MeasureTheory.integral`, `MeasureTheory.Measure.infinitePi`,
  and `Real.ordinaryHypergeometricPfaff` (`PaperLib`).
- **Proof completeness & Remark 1.4 numerical note**: Every mathematical claim in Section 1
  (Theorems 1.1 and 1.3), Section 2 (all five cases `(i.1)`–`(i.5)`, `(ii)`, `(iii)`), Section 3
  (equations `(3.1)`–`(3.2)`, Gaussian limit, small-`y` kernel bound, parity descent, and all
  four parameter branches), Section 4 (Lemmas 3.1–3.5), and the analytic/finite-reduction parts of
  Remark 1.4 (`y = 1, 2, 3`) is proved formally in Lean 4, including an unconditional elementary
  proof of the cited `[SHS24b, Theorem 1.3(vii)]` kernel bound (`studentTG_one_gt_one`) and
  Rainville's contiguous hypergeometric relation (`ordinaryHypergeometricPfaff_rainville_contiguous`).
  In Remark 1.4(ii)–(iii), the Lean development formally proves the exact cutoffs
  `Nat.floor (vZero 2) + 3 = 4651` and `Nat.floor (vZero 3) + 3 = 12375` and reduces
  `studentTT 2`, `studentTH 2`, `studentTT 3`, and `studentTH 3` to the exact finite minima over
  `3 ≤ v ≤ 4651` and `3 ≤ v ≤ 12375`; the further identification of specific numerical minimizers
  (`v = 7`, `v = 3`, `v = 12375`) and decimal approximations (`≈ 0.6826`, `≈ 0.1817`, `≈ 0.9501`,
  `≈ 0.0405`, `≈ 0.986153`, `≈ 0.002700`) reported `"By a Python program"` in the source preprint
  is not re-evaluated in Lean's kernel.
- **Lemma 3.4 remainder note**: In Lemma 3.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:539`),
  the printed formula for `R_4(v)` omits the leading factor `v` used in Step 1 of its proof
  (`Hu-Hu-Huang-Li-2026-2-6.tex:816`). `remainderR4Unscaled_counterexample` refutes the unscaled
  expression at `y = 2, v = 100`, while `remainderR4` and `lemma3_4` formalize the scaled
  definition and prove all downstream theorems cleanly; see [Formalization Notes](#formalization-notes).

## Module Map

- [Papers/arxiv_2602_06758.lean](Papers/arxiv_2602_06758/): Root umbrella module exporting the
  formalization.
- [Defs.lean](Papers/arxiv_2602_06758/Defs.lean): General `probC`, `probT`, `probH` with `HasLaw` bridges, Laplace and
  Student-$t$ infima (`laplaceC`/`T`/`H`, `studentTC`/`T`/`H`), `(1.1)` cutoff functions, and
  Section 3 auxiliary functions (`studentTJ`, `studentTU`, `studentTL`, `studentTKer`,
  `studentTG`, `phi1`, `phi2`, `termE0`, `termE1`, `remainderR0`–`remainderR4`, `remainderRG`).
- [Laplace.lean](Papers/arxiv_2602_06758/Laplace.lean): **Theorem 1.1** and Section 2 cases
  `(i.1)`–`(i.5)`, `(ii)`, `(iii)`, plus `laplace_theorem_1_1_of_hasLaw`.
- [StudentTKernel.lean](Papers/arxiv_2602_06758/StudentTKernel.lean): Hypergeometric CDF formula `(3.1)`
  (`cdf_studentTMeasure_eq_ordinaryHypergeometricPfaff`), Rainville's contiguous relation, `(3.2)`
  equivalence (`studentTJ_succ_two_lt_iff`, `studentTJ_lt_succ_two_iff`), Gaussian limit
  (`tendsto_cdf_studentTMeasure_scaled_atTop`), and unconditional `y ∈ (0, 1]` bound
  (`studentTG_one_gt_one`, `studentTG_gt_one_of_mem_Ioc`).
- [StudentTTaylor.lean](Papers/arxiv_2602_06758/StudentTTaylor.lean): Lagrange-remainder Taylor expansions and
  **Lemmas 3.1–3.3** (`lemma3_1`, `lemma3_2`, `lemma3_3`).
- [StudentTLemmas.lean](Papers/arxiv_2602_06758/StudentTLemmas.lean): **Lemma 3.4** (`lemma3_4`, component bounds
  `termA1_bound`, `termA2_bound`, `remainderR3_bound`, `remainderR4_bound`), unscaled-$R_4$
  counterexample (`remainderR4Unscaled_counterexample`), and large-`v` cutoffs for `y ∈ (1, √3)`
  and `y > √3`.
- [StudentTSqrtThree.lean](Papers/arxiv_2602_06758/StudentTSqrtThree.lean): **Lemma 3.5** (`lemma3_5`, covering all seven
  steps `lemma3_5_step1`, `lemma3_5_step4`, `lemma3_5_step5`, `lemma3_5_step6`) at `y = √3`.
- [StudentTTheorem.lean](Papers/arxiv_2602_06758/StudentTTheorem.lean): Parity descent, **Theorem 1.3**,
  `studentT_theorem_1_3_of_hasLaw`, and joint `Measure.infinitePi` non-vacuity witness
  (`section3_hypotheses_nonvacuous`).
- [StudentTRemark.lean](Papers/arxiv_2602_06758/StudentTRemark.lean): **Remarks 1.2, 1.4, and 1.5** (positivity properties
  `remark_1_2`, `remark_1_5`; `y = 1` exact closed forms `studentTJ_three_one`,
  `studentTJ_four_one`, `remark_1_4_one`; `y = 2` and `y = 3` constant bounds and finite-minimum
  reductions `remark_1_4_two`, `remark_1_4_three`).

## Formalization Notes

Source: Rong-Sheng Hu, Ze-Chun Hu, Zhen Huang, Mu-Xuan Li,
*The infimum values of three probability functions for the Laplace distribution and the student's $t$
distribution*, `arXiv:2602.06758v1` (https://arxiv.org/abs/2602.06758v1, manuscript dated 2026-02-06).

All formalizations, adjustments, and counterexamples below hold unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing leading factor `v` in `R_4(v)` (Lemma 3.4, `Hu-Hu-Huang-Li-2026-2-6.tex:539, 851`)

- **Statement discrepancy**: In Lemma 3.4 (`Hu-Hu-Huang-Li-2026-2-6.tex:539`) and the repeat
  display in Step 1 of its proof (`Hu-Hu-Huang-Li-2026-2-6.tex:851`), the printed definition of
  $R_4(v)$ omits the leading scaling factor $v$:
  $$R_4^{\text{printed}}(v) := \int_0^{L(v)} \left[\frac{e^{\xi_5}}{2} a^2 m^2 + m^2 \left(1 - am + \frac{e^{\xi_5}}{2} a^2 m^2\right) \left(-\frac{a}{2} + \frac{e^{\xi_6}}{8} a^2 m^2\right)\right] dm,$$
  where the Taylor identity
  $e^{-am - am^2/2} - (1 - am) = \frac{e^{\xi_5}}{2} a^2 m^2 + m^2\left(1 - am + \frac{e^{\xi_5}}{2} a^2 m^2\right)\left(-\frac{a}{2} + \frac{e^{\xi_6}}{8} a^2 m^2\right)$
  makes the integrand equal to $e^{-am} e^{-am^2/2} - (1 - am)$.
  However, Step 1 of the proof (`Hu-Hu-Huang-Li-2026-2-6.tex:816`) retains the leading factor $v$
  coming from $v \int_0^{L(v)} e^{E_0(1+m)}\,dm$:
  $$R_4^{\text{repaired}}(v) := v \int_0^{L(v)} \left(e^{-am} e^{-am^2/2} - (1 - am)\right) dm.$$
  Without the factor $v$, the identity $G(v, y) = 1 + \frac{3 - a}{2v} + A_1 + A_2 + R_3(v) + R_4(v)$
  does not hold ($R_4^{\text{printed}}(v)$ is of order $O(1/v^3)$ rather than $O(1/v^2)$). In the
  `.tex`, lines 860–861 bound the unscaled integral $R_4^{\text{printed}}(v)$ via
  $O(L^3(v)) = O(1/v^3)$, whereas the scaled quantity $v \cdot R_4^{\text{printed}}(v)$ satisfies
  lines 816 and 868 and achieves the final bound
  $|R_4^{\text{repaired}}(v)| < \left(\frac{a^2}{3} + a + 1\right)\frac{1}{v^2}$ via the sharper
  integrand bound $\left(\frac{a^2}{2} + \frac{a}{2}\right) m^2$ proved in
  `Papers.arxiv_2602_06758.remainderR4_bound`.
- **Lean counterexample**: `Papers.arxiv_2602_06758.remainderR4Unscaled_counterexample` (in
  `Papers/arxiv_2602_06758/StudentTLemmas.lean`) proves under standard Lean axioms at the valid
  Lemma 3.4 parameters $y = 2, v = 100$ ($V_3(2) \le 100$) that the unscaled integral
  `remainderR4Unscaled (2 ^ 2) 100` is strictly positive and that the expansion using
  `remainderR4Unscaled` differs from `studentTG 100 2`.
- **Lean adjustment and downstream preservation**: `Papers.arxiv_2602_06758.remainderR4` includes
  the leading factor `v`, `Papers.arxiv_2602_06758.remainderR4_bound` proves
  `|remainderR4 (y ^ 2) v| < (y ^ 4 / 3 + y ^ 2 + 1) / v ^ 2`, and
  `Papers.arxiv_2602_06758.lemma3_4` and all downstream theorems in
  `Papers.arxiv_2602_06758` (`StudentTSqrtThree`, `StudentTTheorem`, `StudentTRemark`) are
  formally proved in full.

### Minor Non-Breaking Typographical Notes

The following local display and proof-line slips in `Hu-Hu-Huang-Li-2026-2-6.tex` do not affect the
validity of any theorem statement and are handled directly in the Lean proofs:

- `Hu-Hu-Huang-Li-2026-2-6.tex:151`: prints $\operatorname{Var}(X_v) = \sqrt{v / (v - 2)}$ instead of
  $v / (v - 2)$ (lines 154–155 use the intended $\sqrt{v / (v - 2)}$ for $\sqrt{\operatorname{Var}(X_v)}$).
- `Hu-Hu-Huang-Li-2026-2-6.tex:330`: writes $T(y)$ on the left-hand side of the display evaluating
  $H(y)$ in the proof of Theorem 1.1(iii).
- `Hu-Hu-Huang-Li-2026-2-6.tex:618`: writes hardcoded `Theorem 1.2(ii)(iii)` in the proof heading
  for **Theorem 1.3** (the theorem counter is incremented by Remark 1.2 on line 142, so the second
  main theorem compiles as Theorem 1.3).
- `Hu-Hu-Huang-Li-2026-2-6.tex:664`: writes $< \frac{3}{v^2} = \frac{C_0}{v^3}$ ($v^2$ typo in
  the middle fraction; the bound $< C_0 / v^3$ holds directly from lines 663–664).
- `Hu-Hu-Huang-Li-2026-2-6.tex:992, 1208`: writes $\sqrt{171 / 4}$ and $d_1 = 171 / 4$ instead of
  $d_1 = 243 / 4$ (line 960 correctly sets $d_1 = 243 / 4$, which is used in $d_3 = 1648$ at line
  1223, and both $\sqrt{243 / 2} \le 100$ and $(4 d_1 + 343) / v^3$ hold with $d_1 = 243 / 4$).
- `Hu-Hu-Huang-Li-2026-2-6.tex:1007, 1101, 1156, 1160`: minor notation slips ($R'_2$ vs $\bar{R}_2$,
  extra `, x` argument on $\bar{R}_3, \bar{R}_4, \bar{R}_5, \bar{R}_6$, and $A'_3$ vs $\bar{A}_3$).
- `Hu-Hu-Huang-Li-2026-2-6.tex:1199-1200`: inserts an unintended factor $1 / 2$ in the upper bound
  $\frac{d_1 \cdot \frac{27}{4}}{2 v^2}$ for $|\bar{R}_1 \bar{E}_1 / v^2|$ ($\bar{E}_1 < 27 / 4$
  yields $27 d_1 / (4 v^2)$, not $27 d_1 / (8 v^2)$). For $v \ge 198$, the cutoff gives
  $m \le L(v) < 1 / 100$ and $0 \le \bar{E}_1(1 + m) \le 1 / 10$, which gives the much sharper bound
  $< 7 / v^2$ proved in `Papers.arxiv_2602_06758.lemma3_5_step6`, leaving Step 6 and Lemma 3.5
  completely valid.
