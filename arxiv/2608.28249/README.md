# Formalization of `arXiv:2608.28249`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michał Dymowski, *"Lattice points in high-dimensional $\ell^q$ balls with small radii"* (`arXiv:2608.28249v1`, 2026, `math.NT`).

## Source & Attribution

- **Title**: *Lattice points in high-dimensional $\ell^q$ balls with small radii*
- **Author(s)**: Michał Dymowski
- **Copyright**: Copyright © 2026 Michał Dymowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28249 (`arXiv:2608.28249v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2608_28249`, are built on canonical `PiLp`, `PowerSeries`, and analytic combinatorics carriers from `Mathlib`, `TauCeti`, and `PaperLib`, and are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero imported megatheorems and zero open-conjecture axioms.

- Every compiled definition, lemma, proposition, theorem, proof argument, and remark (Remarks 1–5) of `main.tex` (`arXiv:2608.28249v1`) is formalized in full.
- For Remark 1, the source explicitly omits the maximal-function bound itself (citing a separate preprint by Niksiński) and notes that the small-scale asymptotics of the averaging denominator follow from Theorem 2.2; the formalization defines the discrete Hardy–Littlewood averaging operator `discreteAverageOp`, verifies radius membership `mem_discreteAverageSet_lqBall_pow`, and proves the uniform two-sided asymptotic equivalence for the averaging denominator in `discreteAverageOp_lqBall_denominator_equiv`.
- Four minor statement discrepancies in `main.tex` (an omitted nonzero cubic term in Theorem 1.1, a display typo $\sqrt{k} S$ in Section 2, nonpositive $\alpha \le 0$ in Proposition 3.2, and a shifted Cauchy exponent $z^{-(k+1)}$ in Remark 4) are formally refuted by explicit counterexamples under standard Lean axioms and proved in sharp repaired form; see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2608_28249.lean`: root re-export module for `Papers.arxiv_2608_28249`.
- `Papers/arxiv_2608_28249/Defs.lean`: geometric $\ell^q$ spheres `lqSphere` and balls `lqBall` in `PiLp`, integer lattice sets `lqSphereLattice`/`lqBallLattice` and counts `lqSphereCount`/`lqBallCount`, the discrete averaging operator `discreteAverageOp`, two-sided uniform equivalence `approxEquiv`, and the generating function `hqSeries` / `hq`.
- `Papers/arxiv_2608_28249/GeneratingFunctions.lean`: generating series identities (`hasSum_lqSphereCount_mul_pow`, `hasSum_lqBallCount_mul_pow`), Cauchy contour and polar integrals (`lqSphereCount_eq_circleIntegral`, `lqBallCount_eq_circleIntegral`, `lqSphereCount_eq_polarIntegral`, `lqBallCount_eq_polarIntegral`), Delannoy and signed-coordinate combinatorial bounds, and `sum_l2SphereCount_ne_lqBallCount_counterexample`.
- `Papers/arxiv_2608_28249/SaddlePointExistence.lean`: monotonicity, continuity, and boundary limits of `tiltedMean`, Lemma 3.1 (`lem_3_5`, `lem_3_5_complex`), and the canonical saddle point `saddlePoint`.
- `Papers/arxiv_2608_28249/LagrangeInversionBounds.lean`: uniform analytic bounds on `hq`, `deriv (hq q)`, and `Hq`, Rouché existence/uniqueness `existsUnique_ball_Hq_eq` for `invHq`, Cauchy coefficient bounds `norm_rCoeff_le`, and series convergence `hasSum_rCoeff_mul_pow_invHq`.
- `Papers/arxiv_2608_28249/LagrangeCoefficients.lean`: `PowerSeries.lagrangeSeries` bridge (`rSeries_eq_lagrangeSeries`), exact initial coefficients (`rCoeff_eq_half`, `rCoeff_two_pow`), first-order bounds (`norm_invHq_sub_half_le`, `invHq_bounds_of_pos`), and counterexamples `thm_3_6_nonpos_alpha_counterexample` and `rem_r_function_cauchy_power_counterexample`.
- `Papers/arxiv_2608_28249/TaylorArcEstimates.lean`: identification `saddlePoint_ofReal_eq_invHq`, phase `fq`, critical-point and second/third derivative estimates, quadratic arc Taylor bound `fq_arc_taylor`, polar phase bounds `abs_φq_le` and `ψq_bounds`, and minor-arc exponential decay `norm_hq_div_evalAt_pow_saddlePoint_le_exp`.
- `Papers/arxiv_2608_28249/ExponentExpansion.lean`: holomorphic exponent `bq`, saddle identity `exp_saddlePoint_eq_bq`, exact coefficients `bCoeff_zero`, `bCoeff_eq_neg_inv_mul`, `bCoeff_two_pow_sub_one`, Taylor expansion `bq_eq_expansion`, stabilization `bCoeff_indep_of_gt`, Cauchy bounds `abs_bCoeff_le`, and truncation error bound `bq_truncation_error_le`.
- `Papers/arxiv_2608_28249/SaddlePointAsymptotics.lean`: small-`n` combinatorial regime `small_n_hform_bounds`, major/minor-arc ball upper bound `large_n_lqBallCount_le` (`W_1, W_2`), major/minor-arc sphere lower bound `large_n_lqSphereCount_ge` (`V_1, V_2`), and `hform_approx`.
- `Papers/arxiv_2608_28249/MainTheorems.lean`: `expform_approx`, `thm_3_4`, cubic coefficients `bCoeff_two_three` and `bCoeff_ge_three_three`, `thm_3_4_partial_counterexample`, `thm_3_4_partial_repaired`, `discreteAverageOp_lqBall_denominator_equiv`, `remark_2_coefficient_stabilization`, `remark_3_truncated_expform`, and `main_hypotheses_nonvacuous`.

## Theorem Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2608_28249.*`) | Notes |
| :--- | :--- | :--- |
| Section 1 & Section 1.1 (`134–190`) | `lqSphere`, `lqBall`, `lqSphereCount_eq_ncard`, `lqBallCount_eq_ncard`, `discreteAverageSet`, `discreteAverageOp`, `approxEquiv` | Canonical `PiLp` geometry and lattice counts |
| Theorem 1.1 (`140–151`) | `thm_3_4_partial_counterexample`, `thm_3_4_partial_repaired`, `bCoeff_two_three`, `bCoeff_ge_three_three` | Literal $b_{3,q} = 0$ claim refuted; repaired with cubic term `bCoeff q 3` |
| Remark 1 (`153–163`) | `mem_discreteAverageSet_lqBall_pow`, `discreteAverageOp_lqBall_one`, `discreteAverageOp_lqBall_denominator_equiv` | Operator definition, radius membership, and denominator asymptotics |
| Remark 2 (`165–167`) | `bCoeff_indep_of_gt`, `remark_2_coefficient_stabilization` | Stabilization of initial $2^K - 1$ coefficients for $q > K$ |
| Definition 2.1 (`200–206`) | `hqSeries`, `hq`, `hq_analyticOnNhd`, `hasSum_hq_nat`, `hasSum_hq_int` | Holomorphic on unit disk |
| Section 2, eq. (2.1) (`207–221`) | `hasSum_lqSphereCount_mul_pow`, `hasSum_lqBallCount_mul_pow`, `lqBallCount_eq_sum_lqSphereCount`, `lqSphereCount_eq_circleIntegral`, `lqBallCount_eq_circleIntegral`, `sum_l2SphereCount_ne_lqBallCount_counterexample` | Line 213 $\sqrt{k} S$ typo refuted and repaired |
| Theorem 2.2 (`229–248`) | `hform_approx`, `expform_approx`, `thm_3_4`, `bq_eq_expansion` | Proven uniformly with $c = (1 / 64)^4$ |
| Remark 3 (`249–251`) | `nat_le_rpow_iff_mul_rpow_le_one`, `bq_truncation_error_le`, `remark_3_truncated_expform` | Uniform truncated exponential approximation for $n \le d^{(K+1)/(K+2)}$ |
| Lemma 3.1 (`258–284`) | `lem_3_5`, `lem_3_5_complex`, `saddlePoint`, `tiltedMean_saddlePoint` | Existence and uniqueness of saddle point on $(0, 1)$ |
| Proposition 3.2 (`291–314`) | `existsUnique_ball_Hq_eq`, `hasSum_rCoeff_mul_pow_invHq`, `rCoeff_eq_half`, `rCoeff_two_pow`, `thm_3_6_nonpos_alpha_counterexample` | Repaired for $0 < \alpha$; $\alpha \le 0$ refuted |
| Remark 4 (`316–333`) | `norm_hq_sub_one_le`, `one_lt_norm_deriv_hq`, `rCoeff_eq_circleIntegral`, `abs_rCoeff_le_inv_mul`, `invHq_analyticOnNhd`, `rem_r_function_cauchy_power_counterexample` | Repaired Cauchy power $z^{-k}$; $z^{-(k+1)}$ refuted |
| Remark 5 (`335–344`) | `norm_invHq_sub_half_le`, `invHq_bounds_of_pos`, `abs_saddlePoint_sub_half_le`, `saddlePoint_bounds_of_pos` | Uniform first-order saddle-point bounds |
| Section 3, eqs. (3.2)–(3.3) (`346–378`) | `fq`, `fq_analyticOnNhd`, `cexp_nat_mul_fq`, `deriv_fq_saddlePoint`, `deriv_deriv_fq_saddlePoint_bounds`, `norm_iteratedDeriv_three_fq_le`, `fq_arc_taylor` | Circular-arc quadratic expansion (3.3) |
| Proof of Theorem 2.2 (`384–558`) | `small_n_hform_bounds`, `large_n_lqBallCount_le`, `large_n_lqSphereCount_ge`, `exp_saddlePoint_eq_bq`, `main_hypotheses_nonvacuous` | End-to-end proof + joint non-vacuity witness |

## Formalization Notes

Formalization notes on statement discrepancies observed in `main.tex` (*Lattice points in high-dimensional $\ell^q$ balls with small radii*, Michał Dymowski, `arXiv:2608.28249v1`, 2026). Every item below is a minor, locally repairable discrepancy proved false in its literal compiled form by a counterexample theorem inside `namespace Papers.arxiv_2608_28249` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), paired with its repaired Lean statement.

### 1. Omitted cubic term in Theorem 1.1 (`main.tex:148`)

- **Compiled source text**: In Theorem 1.1 (`main.tex:146-149`), the Taylor expansion of $b_q(\alpha)$ around the origin is written as
  $$b_q(\alpha) = 1 - \frac{1}{2}\alpha - \frac{1}{6}\alpha^2 + \sum_{k=4}^\infty b_{k,q}\alpha^k,$$
  jumping from $k = 2$ to $k = 4$ and omitting the $\alpha^3$ term.
- **Discrepancy**: Comparing against the general formula in Theorem 2.2 (`main.tex:245`), the cubic coefficient $b_{3,q}$ is nonzero for every $q \ge 2$:
  - for $q = 2$, $2^q - 1 = 3$ and $b_{3,2} = \frac{1}{2^3} - \frac{1}{4 \cdot 3} = \frac{1}{8} - \frac{1}{12} = \frac{1}{24}$;
  - for $q \ge 3$, $3 \le 2^q - 2$ and $b_{3,q} = -\frac{1}{3 \cdot 4} = -\frac{1}{12}$.
- **Formal refutation**: `Papers.arxiv_2608_28249.thm_3_4_partial_counterexample` proves that no $c \in (0, 1)$, holomorphic family $B_q$ on $|z| \le c$ satisfying the asymptotic estimate (1.1), and sequence of tail coefficients $b_{k,q} \in \mathbb{C}$ ($k \ge 4$) can admit the literal expansion with zero $\alpha^3$ term (`bCoeff_two_three` and `bCoeff_ge_three_three` evaluate $b_{3,q}$ explicitly).
- **Repaired formalization**: `Papers.arxiv_2608_28249.thm_3_4_partial_repaired` establishes the statement on $c = (1/64)^4$ with the cubic term `(bCoeff q 3 : ℂ) * α ^ 3` restored.

### 2. Generating-series display typo $\sqrt{k} S$ (`main.tex:213`)

- **Compiled source text**: At `main.tex:212-214`, the intermediate ball generating-function identity writes
  $$\frac{h_q(z)^d}{1-z} = \sum_{n=0}^\infty \Big( \sum_{k=0}^n \big|\sqrt{k} S\big| \Big) z^n = \sum_{n=0}^\infty \big|n^{1/q} B^q\big| z^n,$$
  using the $q = 2$ radius $\sqrt{k}$ and dropping the superscript $q$ on $S$.
- **Discrepancy**: For $q \neq 2$, $\sum_{k=0}^n |k^{1/2} S^2|$ does not equal $|n^{1/q} B^q|$ (for example, at $d = 1$, $q = 3$, $n = 4$, $\sum_{k=0}^4 |k^{1/2} S^2| = 1 + 2 + 0 + 0 + 2 = 5$, whereas $|4^{1/3} B^3| = 3$).
- **Formal refutation**: `Papers.arxiv_2608_28249.sum_l2SphereCount_ne_lqBallCount_counterexample`.
- **Repaired formalization**: `Papers.arxiv_2608_28249.lqBallCount_eq_sum_lqSphereCount` and `Papers.arxiv_2608_28249.hasSum_lqBallCount_mul_pow` use $\sum_{k=0}^n |k^{1/q} S^q|$ for arbitrary $q \ge 1$.

### 3. Nonpositive $\alpha \le 0$ included in Proposition 3.2 (`main.tex:293-297`)

- **Compiled source text**: Proposition 3.2 (`main.tex:293-297`) states that for all $q \in \mathbb{N}_{\ge 2}$ and all $|\alpha| < c_1$, the equation $z h'_q(z) / h_q(z) = \alpha$ has a unique solution $r$ satisfying $r \in (0, 1)$.
- **Discrepancy**: Because $h_q(r) > 0$ and $h'_q(r) > 0$ for every $r \in (0, 1)$, we have $r h'_q(r) / h_q(r) > 0$ on $(0, 1)$, so no solution $r \in (0, 1)$ exists when $\alpha \le 0$.
- **Formal refutation**: `Papers.arxiv_2608_28249.thm_3_6_nonpos_alpha_counterexample` proves that for every $q \ge 2$ and $\alpha \le 0$, no $r \in (0, 1)$ solves $r h'_q(r) / h_q(r) = \alpha$.
- **Repaired formalization**: `Papers.arxiv_2608_28249.existsUnique_ball_Hq_eq` provides the unique complex solution `invHq q α` inside $|z| < 1/16$ for $|\alpha| < 1/32$, and `Papers.arxiv_2608_28249.invHq_ofReal_re_mem_Ioo` and `Papers.arxiv_2608_28249.tiltedMean_invHq_re_eq` verify $r \in (0, 1)$ on the positive real range $0 < \alpha < 1/32$.

### 4. Cauchy integrand exponent $z^{-(k+1)}$ in Remark 4 (`main.tex:327-328`)

- **Compiled source text**: In Remark 4 (`main.tex:327-328`), Cauchy's integral representation for the $(k - 1)$-th derivative is written as
  $$|a_{k,q}| = \frac{1}{k!} \left| \Big\{ \frac{d^{k-1}}{dz^{k-1}} \Big(\frac{h_q(z)}{h'_q(z)}\Big)^k \Big\}_{z=0} \right| = \frac{1}{2\pi k} \left| \int_{|\cdot|=1/16} \Big(\frac{h_q(z)}{h'_q(z)}\Big)^k \frac{1}{z^{k+1}}\,dz \right|.$$
- **Discrepancy**: By Cauchy's integral formula for the $(k - 1)$-th derivative ($k \ge 1$), the denominator exponent is $(k - 1) + 1 = k$, i.e. $z^{-k}$ rather than $z^{-(k+1)}$. With $z^{-(k+1)}$, the integral extracts the first derivative rather than the zeroth derivative at $k = 1$; at $q = 2, k = 1$, $\oint_{|z|=1/16} (h_2(z)/h'_2(z)) z^{-2}\,dz = 2\pi i$, so $(2\pi \cdot 1)^{-1} \|\oint_{|z|=1/16} (h_2(z)/h'_2(z)) z^{-2}\,dz\| = 1 \neq \frac{1}{2} = |a_{1,2}|$ (and $(2\pi i)^{-1} \oint \dots = 1 \neq \frac{1}{2}$). Replacing $z^{-(k+1)}$ by $z^{-k}$ changes the radius estimate from $3^k 16^k / k$ to $3^k 16^{k-1} / k$, strengthening the bound and preserving $|a_{k,q}| < 64^k$.
- **Formal refutation**: `Papers.arxiv_2608_28249.rem_r_function_cauchy_power_counterexample` refutes both the literal normed equality and the unnormed complex integral equality at $q = 2, k = 1$.
- **Repaired formalization**: `Papers.arxiv_2608_28249.rCoeff_eq_circleIntegral` uses $z^{-k}$ and `Papers.arxiv_2608_28249.abs_rCoeff_le_inv_mul` proves $|a_{k,q}| \le 16^{k-1} 3^k / k < 64^k$.
