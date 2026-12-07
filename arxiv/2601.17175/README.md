# Beyond Wald's Equation and the Optional Sampling Theorem (`arXiv:2601.17175v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Beyond Wald's Equation and the Optional Sampling Theorem*
- **Author(s)**: Michael J. Klass, Victor H. de la Pena
- **Copyright**: Copyright © 2026 Michael J. Klass, Victor H. de la Pena (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.17175 (`arXiv:2601.17175v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, corollaries, examples, applications, and counterexamples in `arXiv:2601.17175v2`
(`arXiv.tex`, lines 1–356) are formalized inside
`namespace Papers.arxiv_2601_17175` on canonical `Mathlib` and `TauCeti` probability carriers
(`MeasureTheory.Filtration`, `MeasureTheory.Martingale`, `MeasureTheory.Submartingale`,
`MeasureTheory.IsStoppingTime`, `MeasureTheory.stoppedValue`, `MeasureTheory.stoppedProcess`,
`MeasureTheory.hittingAfter`, `TauCeti.Probability.integerWalk`, and
`TauCeti.Probability.rademacherMeasure`) and verified under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Two localized arithmetic/quantification issues in `arXiv:2601.17175v2` (the geometric overshoot
constant $\frac{p}{1-p}$ vs. $\frac{1}{1-p}$ for $C(2,p)/F(2,p)$ in Section 3.3, and the
single-level $\limsup_{n\to\infty} M_n = \infty$ remark in Theorem 4.1, plus the i.i.d./wobble
clarification for $F_1$ in Section 3.3) are documented with explicit standard-Lean-axioms
counterexamples and exact repaired theorems in [Formalization Notes](#formalization-notes); all
theorems, corollaries, examples, and counterexamples in the paper are formalized in full.

## Module Map & Source Correspondence

| Module | Source Section (`arXiv.tex`) | Main Declarations (`namespace Papers.arxiv_2601_17175`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2601_17175/StoppedIntegrability.lean` | Section 3.1: Theorem 3.1 (lines 79–97) | `lintegral_stoppedValue_lt_top_iff_tendsto_tail`, `lintegral_stoppedValue_lt_top_iff_tendsto_strictTail`, `integrableOn_stoppedValue_lt_top_iff_tendsto_lintegral_tail`, `integrableOn_stoppedValue_lt_top_iff_tendsto_tail`, `integrableOn_stoppedValue_lt_top_iff_tendsto_strictTail`, `integrableOn_stoppedValue_lt_top_iff_exists_tail`, `exists_nonvacuous_theorem_3_1_integrable`, `exists_nonvacuous_theorem_3_1_nonintegrable` |
| `Papers/arxiv_2601_17175/StoppedExpectation.lean` | Section 3.2: Theorem 3.2, Corollary 3.3, Corollary 3.4 (lines 99–153) | `stoppedExpectation`, `tendsto_setIntegral_gt_eq_neg_stoppedExpectation`, `exists_stoppedExpectation_and_tendsto_tail`, `tendsto_setIntegral_gt_comp_continuousLinearMap`, `nonvacuous_theorem_3_2_positive_infinite_stopping_prob`, `exists_nonvacuous_theorem_3_2`, `lintegral_norm_stoppedExpectation_rpow_le_liminf`, `lintegral_abs_stoppedExpectation_comp_rpow_le_liminf`, `ofReal_norm_stoppedExpectation_rpow_le_liminf`, `norm_stoppedExpectation_rpow_le_liminf`, `abs_stoppedExpectation_rpow_le_liminf`, `ofReal_abs_stoppedExpectation_comp_rpow_le_liminf`, `abs_stoppedExpectation_comp_rpow_le_liminf`, `ofReal_sq_stoppedExpectation_le_liminf_nat_mul_measureReal`, `sq_stoppedExpectation_le_liminf_nat_mul_measureReal` |
| `Papers/arxiv_2601_17175/ExcursionExample.lean` | Section 3.2: Example 1 (line 127) | `hittingAfterStoppingTime`, `excursionEven`, `excursionOdd`, `randomizedExcursionTime`, `enlargedFiltration`, `isStoppingTime_randomizedExcursionTime`, `martingale_enlargedFiltration`, `integrableOn_stoppedValue_randomizedExcursionTime`, `abs_stoppedExpectation_randomizedExcursionTime_lt_of_prob`, `tendsto_setIntegral_abs_stoppedValue_min_randomizedExcursionTime_atTop`, `tendsto_integral_abs_stoppedValue_min_randomizedExcursionTime_atTop`, `example1_randomizedExcursionTime_summary`, `exists_nonvacuous_example1_witness` |
| `Papers/arxiv_2601_17175/OvershootFramework.lean` | Section 3.4: Theorem 3.5 (lines 168–190), Section 4 predicates & integrability characterization (lines 191–202, 262–263) | `firstPositiveTime`, `firstPositiveTimePos`, `firstExceedTime`, `crossingEvent`, `integral_stoppedValue_firstExceedTime_le`, `integral_stoppedValue_firstExceedTime_eq`, `theorem_3_5_le`, `theorem_3_5_eq`, `theorem_3_5_le_of_condExp`, `theorem_3_5_eq_of_condExp`, `HasAsymptoticWobble`, `HasBoundedOvershoot`, `HasBoundedOvershootAt`, `setIntegral_firstExceedTime_eq_measureReal_mul_overshoot`, `lintegral_stoppedValue_firstExceedTime_lt_top_iff_summable`, `integrableOn_stoppedValue_firstExceedTime_iff_summable`, `integrableOn_stoppedValue_firstExceedTime_iff_summable_overshoot`, `hasSum_integral_firstExceedTime_overshoot`, `nonvacuity_theorem_3_5` |
| `Papers/arxiv_2601_17175/MartingaleFamilies.lean` | Section 3.3: Three families $C_1/F_1$, $C(2, p)/F(2, p)$, $C(3, a)/F(3, a)$ (lines 154–166) | `MemC1`, `condExp_pos_eq_one_of_memC1`, `MemF1`, `memF1_partialSum_of_memC1`, `integral_stoppedValue_firstExceedTime_of_memF1`, `integral_stoppedValue_firstExceedTime_real_of_memF1`, `MemC2`, `condExp_gt_nat_eq_of_memC2`, `condExp_gt_nat_ne_v2_formula_of_memC2`, `MemF2`, `memF2_partialSum_of_memC2`, `integral_stoppedValue_firstExceedTime_of_memF2`, `integral_stoppedValue_firstExceedTime_real_of_memF2`, `c2_verbatim_tail_ne_v2_formula`, `MemC3`, `condExp_gt_eq_of_memC3`, `MemF3`, `memF3_partialSum_of_memC3`, `integral_stoppedValue_firstExceedTime_of_memF3` |
| `Papers/arxiv_2601_17175/MartingaleFamilyWitnesses.lean` | Section 3.3: Witnesses, $v2$ refutation, & Theorem 4.1 finiteness for the three families | `c2StepMeasure`, `exists_memF2_stoppedExpectation_ne_v2_formula`, `stoppedExpectation_ne_v2_formula_of_memF2`, `c3StepMeasure`, `exists_memF3_witness`, `hasAsymptoticWobble_partialSum_of_iIndepFun_of_prob_abs_pos`, `ae_firstExceedTime_lt_top_of_memF1_of_wobble`, `ae_firstExceedTime_lt_top_of_memF2_of_wobble`, `ae_firstExceedTime_lt_top_of_memF3_of_wobble`, `ae_firstExceedTime_lt_top_of_iid_memC1`, `ae_firstExceedTime_lt_top_of_iid_memC2`, `ae_firstExceedTime_lt_top_of_iid_memC3`, `memF1_counterexample1Walk`, `exists_memF1_not_ae_firstExceedTime_lt_top` |
| `Papers/arxiv_2601_17175/RandomWalkApplication.lean` | Section 3.2 / Corollary 3.4 SRW illustration & Section 6 Polynomial Martingales (lines 284–291) | `srwLaw`, `srwFirstPos`, `srwHitOne`, `ae_srwFirstPos_lt_top`, `ae_stoppedValue_srwFirstPos_eq_one`, `srwLaw_real_srwFirstPos_gt_eq_choose`, `integral_srw_indicator_srwFirstPos_gt`, `integral_sq_srw_indicator_srwFirstPos_gt_even`, `integral_sq_srw_indicator_srwFirstPos_gt_odd`, `tendsto_sqrt_mul_srwFirstPos_gt`, `tendsto_integral_srw_indicator_srwFirstPos_gt`, `tendsto_integral_sq_srw_indicator_srwFirstPos_gt_div_sqrt`, `tendsto_srwFirstPos_gt_mul_integral_sq`, `quadraticMartingale`, `martingale_quadraticMartingale`, `unitVarQuadraticMartingale`, `martingale_unitVarQuadraticMartingale`, `exists_rademacher_polynomial_martingale_witness` |
| `Papers/arxiv_2601_17175/StoppingFiniteness.lean` | Section 4: Theorem 4.1 & Comment (lines 191–250) | `twoSidedExitTimeAt`, `truncIncrementAt`, `truncSubmartingaleAt`, `submartingale_stoppedProcess_truncSubmartingaleAt`, `ae_exists_tendsto_stoppedProcess_truncSubmartingaleAt`, `measureReal_twoSidedExitTimeAt_lt_top_eq_one`, `measureReal_firstExceedTime_lt_top_eq_one`, `theorem_4_1_submartingale_at`, `theorem_4_1_at`, `theorem_4_1_at_condExp`, `ae_limsup_eq_top_of_forall_hasBoundedOvershootAt`, `ae_limsup_eq_top_of_bdd_upward_step`, `theorem_4_1`, `nonvacuity_theorem_4_1`, `nonvacuity_theorem_4_1_at` |
| `Papers/arxiv_2601_17175/StoppingExamples.lean` | Section 4: Theorem 4.1 `limsup` counterexample (line 201), Example 3 (lines 251–255), Example 4 (lines 257–260) | `th41CounterWalk`, `martingale_th41CounterWalk`, `hasAsymptoticWobble_th41CounterWalk`, `hasBoundedOvershootAt_th41CounterWalk`, `one_eighth_le_th41CounterMeasure_real_forall_le_two`, `not_ae_forall_frequently_gt_th41CounterWalk`, `not_ae_limsup_ereal_eq_top_th41CounterWalk`, `example3Walk`, `martingale_example3Walk`, `tendsto_example3Measure_real_pos`, `example3Measure_real_firstPositiveTimePos_eq_le`, `hasAsymptoticWobble_example3Walk`, `not_exists_hasBoundedOvershoot_example3Walk`, `measureReal_firstPositiveTimePos_lt_top_example3Walk`, `zero_lt_integral_stoppedValue_example3Walk`, `example4Walk`, `martingale_example4Walk`, `ae_eventually_example4Step_eq_one`, `ae_tendsto_example4Walk_atTop`, `not_ae_frequently_lt_example4Walk`, `firstBelowTime`, `example4Measure_real_firstBelowTime_eq_top_pos`, `not_exists_hasBoundedOvershoot_neg_example4Walk` |
| `Papers/arxiv_2601_17175/StoppingCounterexamples.lean` | Section 5: Counterexamples 1 & 2 (lines 265–283) | `counterexample1Measure`, `counterexample1Walk`, `martingale_counterexample1Walk`, `hasBoundedOvershoot_counterexample1Walk`, `not_hasAsymptoticWobble_counterexample1Walk`, `counterexample1Measure_real_firstPositiveTimePos_eq_top_pos`, `counterexample1_summary`, `counterexample2Measure`, `counterexample2Walk`, `martingale_counterexample2Walk`, `hasAsymptoticWobble_counterexample2Walk`, `not_exists_hasBoundedOvershoot_counterexample2Walk`, `counterexample2Measure_real_firstPositiveTimePos_eq_top_pos`, `counterexample2_summary` |

## Formalization Notes

Below we record the formalization divergences and clarifications encountered while verifying
`arXiv:2601.17175v2` (`arXiv.tex`), together with their compiling
counterexamples and exact repaired theorems.

---

### 1. Section 3.3 Family $C(2, p)$ / $F(2, p)$: Conditional Expected Overshoot (`arXiv.tex:161, 166`)

### Source Statement
In Section 3.3 (`arXiv.tex:161`), the family $C(2, p)$ ($0 < p < 1$) is defined as integer-valued
mean-zero random variables $X$ with positive-tail probabilities
$$\mathbb{P}(X = k) = c (1 - p) p^k \quad \text{for all integers } k > 0,$$
where $c > 0$ and $p c < 1$. Line 161 states that for each nonnegative integer $k$,
$E(X \mid X > k) = k + \frac{p}{1 - p}$, and line 166 states that for a martingale in $F(2, p)$
and any $h \ge 0$,
$$\mathbb{E}[M_{T_h} \mathbf{1}(T_h < \infty)] = \left([h] + \frac{p}{1 - p}\right) \mathbb{P}(T_h < \infty).$$

### Mathematical Analysis
Because $X$ is integer-valued, the strict exceedance event $\{X > k\}$ equals $\{X \ge k + 1\}$, so
$$\mathbb{P}(X > k) = \sum_{j = k + 1}^{\infty} c (1 - p) p^j = c p^{k + 1},$$
and
$$\mathbb{E}[X \mathbf{1}(X > k)] = \sum_{m = 1}^{\infty} (k + m) c (1 - p) p^{k + m} = \left(k + \frac{1}{1 - p}\right) c p^{k + 1}.$$
Therefore $\mathbb{E}(X \mid X > k) = k + \frac{1}{1 - p} = (k + 1) + \frac{p}{1 - p}$, and for
$M \in F(2, p)$ with $M_0 \le h$ a.s.,
$$\mathbb{E}[M_{T_h} \mathbf{1}(T_h < \infty)] = \left([h] + \frac{1}{1 - p}\right) \mathbb{P}(T_h < \infty).$$
In particular, for $k = 0$ and $h = 0$, $M_{T_0} \ge 1$ everywhere on $\{T_0 < \infty\}$, whereas
$\frac{p}{1 - p} < 1$ whenever $0 < p < \frac{1}{2}$.

In addition, the closing remark of `arXiv.tex:166` (*"Moreover, by the upcoming Theorem 4.1, it
will follow that $P(T_h < \infty) = 1$ for all three martingale families"*) holds for all
i.i.d. partial-sum martingales (Section 1, line 60) and all conditional-family martingales
satisfying Condition (i) (`HasAsymptoticWobble`), whereas arbitrary time-inhomogeneous martingales
whose conditional increments lie in $C_1$ include Counterexample 1 (`counterexample1Walk`), which
satisfies `MemF1` yet has $\mathbb{P}(T_0 = \infty) \ge \frac{1}{4} > 0$.

### Lean Declarations
- Exact formulas: `condExp_gt_nat_eq_of_memC2`, `integral_stoppedValue_firstExceedTime_real_of_memF2`
  (`Papers/arxiv_2601_17175/MartingaleFamilies.lean`).
- Refutations of the `v2` $\frac{p}{1 - p}$ formula:
  `condExp_gt_nat_ne_v2_formula_of_memC2`, `c2_verbatim_tail_ne_v2_formula`,
  `stoppedExpectation_ne_v2_formula_of_memF2`, `exists_memF2_stoppedExpectation_ne_v2_formula`
  (`Papers/arxiv_2601_17175/MartingaleFamilies.lean`,
  `Papers/arxiv_2601_17175/MartingaleFamilyWitnesses.lean`).
- Almost-sure finiteness for all three families under i.i.d. increments or `HasAsymptoticWobble`,
  and non-stationary $F_1$ counterexample:
  `ae_firstExceedTime_lt_top_of_iid_memC1`, `ae_firstExceedTime_lt_top_of_iid_memC2`,
  `ae_firstExceedTime_lt_top_of_iid_memC3`, `ae_firstExceedTime_lt_top_of_memF1_of_wobble`,
  `ae_firstExceedTime_lt_top_of_memF2_of_wobble`, `ae_firstExceedTime_lt_top_of_memF3_of_wobble`,
  `memF1_counterexample1Walk`, `exists_memF1_not_ae_firstExceedTime_lt_top`
  (`Papers/arxiv_2601_17175/MartingaleFamilyWitnesses.lean`).

---

### 2. Section 4 Theorem 4.1: Single-Level Condition (ii) vs. $\limsup_{n \to \infty} M_n = \infty$ (`arXiv.tex:193–202`)

### Source Statement
Theorem 4.1 (`arXiv.tex:193–202`) fixes a nonnegative real number $r \ge 0$, defines
$T_r = \inf\{n \ge 1 : M_n > r\}$, and assumes Condition (i) (`HasAsymptoticWobble`) together with
Condition (ii) at that level $r$ ($\exists B < \infty$ such that
$\mathbb{E}(M_n \mid T_r = n) \le r + B$ a.s. for all $n \ge 1$). It concludes:
$$\mathbb{P}(T_r < \infty) = 1, \quad \mathbb{E}[M_{T_r}] \le r + B, \quad \text{Theorem 3.2 holds for } T = T_r, \quad \text{and } \limsup_{n \to \infty} M_n = \infty \text{ a.s.}$$

### Mathematical Analysis
The primary conclusions ($\mathbb{P}(T_r < \infty) = 1$, $\mathbb{E}[M_{T_r}] \le r + B$,
Theorem 3.2 holding for $T = T_r$, and the Comment extension on `arXiv.tex:247–248` to
submartingales with $\mathbb{E}[M_0] \ge 0$) all hold verbatim for every fixed $r \ge 0$ without
assuming $M_0 = 0$ (by leaving step $0 \to 1$ untruncated in the submartingale $M_{n, z}$).

However, assuming Condition (ii) at only a single fixed level $r$ (such as $r = 0$) places no
bound on future jumps once $M$ has already exceeded $r$. Taking $M_0 = 0$, $M_1 = \pm 2$ with
equal probability $\frac{1}{2}$, running Counterexample 2 increments on $\{M_1 = 2\}$ (so
$T_0 = 1$ already and $\mathbb{P}(\forall n, M_n \le 2) \ge \frac{1}{8}$), and running negated
Counterexample 2 increments on $\{M_1 = -2\}$ (whose upward jumps are $\le 1$) yields a mean-zero
martingale satisfying `HasAsymptoticWobble` and `HasBoundedOvershootAt μ M 0 2`, yet
$\mathbb{P}(\limsup_{n \to \infty} M_n \le 2) \ge \frac{1}{8} > 0$. The conclusion
$\limsup_{n \to \infty} M_n = \infty$ a.s. holds sharply when Condition (ii) is assumed at every
level $r \ge 0$ (for example, when upward steps are uniformly bounded).

### Lean Declarations
- Exact Theorem 4.1 and submartingale extension:
  `theorem_4_1_at`, `theorem_4_1_at_condExp`, `theorem_4_1_submartingale_at`
  (`Papers/arxiv_2601_17175/StoppingFiniteness.lean`).
- Single-level $\limsup M_n = \infty$ counterexample:
  `th41CounterWalk`, `martingale_th41CounterWalk`, `hasAsymptoticWobble_th41CounterWalk`,
  `hasBoundedOvershootAt_th41CounterWalk`,
  `one_eighth_le_th41CounterMeasure_real_forall_le_two`,
  `not_ae_forall_frequently_gt_th41CounterWalk`, `not_ae_limsup_ereal_eq_top_th41CounterWalk`
  (`Papers/arxiv_2601_17175/StoppingExamples.lean`).
- Sharp repair assuming Condition (ii) for all $r \ge 0$ (and bounded-step corollary):
  `ae_limsup_eq_top_of_forall_hasBoundedOvershootAt`,
  `ae_limsup_ereal_eq_top_of_forall_hasBoundedOvershootAt`,
  `ae_limsup_eq_top_of_bdd_upward_step` (`Papers/arxiv_2601_17175/StoppingFiniteness.lean`).

---

### 3. Minor TeX Indexing & Cross-Reference Notes (`arXiv.tex:152, 166, 208, 260`)

- In `arXiv.tex:166`, the Section 3.3 stopped-expectation formulas for $F_1$, $F(2, p)$, and
  $F(3, a)$ hold automatically for origin-started martingales ($M_0 = 0 \le h$, e.g., partial sums
  from Section 1, line 60). For general mean-zero martingales without $M_0 = 0$, the Lean theorems
  (`integral_stoppedValue_firstExceedTime_of_memF1` / `..._real_of_memF1`,
  `integral_stoppedValue_firstExceedTime_of_memF2` / `..._real_of_memF2`, and
  `integral_stoppedValue_firstExceedTime_of_memF3`) make $M_0 \le h$ a.s. explicit so that
  $M_0 > h$ cannot trigger immediate stopping at $T_h = 1$ with unbounded overshoot.
- In `arXiv.tex:208`, the two-sided exit time $T_{r, z}$ is printed with `n > 1`, whereas line 194
  and line 237 ($M_{T_{r, z} \wedge n} I(T_{r, z} > n) \le r$) require `n ≥ 1`, which
  `twoSidedExitTimeAt` uses.
- In `arXiv.tex:152`, "Corollary 3.2" refers to Corollary 3.3 of the `v2` numbering.
- In `arXiv.tex:260`, Example 4 establishes $M_n \to \infty$ a.s. and $\mathbb{P}(T'_r = \infty) > 0$
  for all $r < 0$; Condition (ii) fails for the negated walk $-M_n$ (lower crossings $T'_r$), while
  upper-crossing Condition (ii) (`HasBoundedOvershootAt μ M r 1`) holds for $M_n$ itself since
  $X_n \le 1$.
