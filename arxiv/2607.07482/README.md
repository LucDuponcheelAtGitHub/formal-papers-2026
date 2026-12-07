# There Is No Degree-Independent Bombieri-Type Inequality for Non-Homogeneous Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of J. M. Aldaz, *There is no degree independent Bombieri type inequality for non-homogeneous polynomials* (`arXiv:2607.07482v1`).

## Formalization Notes

J. M. Aldaz, *There is no degree independent Bombieri type inequality for non-homogeneous polynomials*, `arXiv:2607.07482v1` (`Non_BombieriForPolys_ArXiv.tex`).

None.

## Source & Attribution

- **Title**: *There is no degree independent Bombieri type inequality for non-homogeneous polynomials*
- **Author**: J. M. Aldaz (Instituto de Ciencias Matemáticas (CSIC-UAM-UC3M-UCM) and Departamento de Matemáticas, Universidad Autónoma de Madrid)
- **Public-Domain Dedication**: Dedicated to the public domain via the CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (2026); no separate copyright notice is asserted in the compiled `.tex` source.
- **Source**: https://arxiv.org/abs/2607.07482 (`arXiv:2607.07482v1`, category `math.CA`, dated `2026-07-08`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication — https://creativecommons.org/publicdomain/zero/1.0/ (full legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties or representations of any kind, as set forth in Section 4(b) of the CC0 1.0 legal code (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_07482.lean` and `Papers/arxiv_2607_07482/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from `arXiv:2607.07482v1`. No endorsement by or affiliation with the original author is implied.

## Mathematical Scope

All definitions, identities, convergence statements, and impossibility theorems in the compiled source `Non_BombieriForPolys_ArXiv.tex` (`arXiv:2607.07482v1`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero custom or external axioms.

In classical Bombieri inequalities with respect to the unnormalized apolar norm $\|f\|_a = \sqrt{\langle f, f \rangle_a}$ on $\mathbb{C}[z_1, \dots, z_d]$, the multiplicative lower bound $\|P Q\|_a \ge \|P\|_a \|Q\|_a$ holds with constant $1$ whenever at least one of $P, Q$ is homogeneous. Aldaz shows that no degree-independent inequality $C \|P Q\|_a \ge \|P\|_a \|Q\|_a$ ($C > 0$) can hold when both polynomials are non-homogeneous: taking the $m$-th order Taylor polynomials
$$P_{t,m}(z) = \sum_{k=0}^m \frac{t^k}{k!} z^k, \qquad Q_{t,m}(z) = \sum_{k=0}^m \frac{(-1)^k t^k}{k!} z^k$$
of $e^{tz}$ and $e^{-tz}$ for $t > 0$, one has $\|P_{t,m}\|_a \|Q_{t,m}\|_a = \|P_{t,m}\|_a^2 = \sum_{k=0}^m \frac{t^{2k}}{k!} \to e^{t^2}$ as $m \to \infty$, whereas Bargmann's Gaussian Lebesgue integral representation and dominated convergence yield $\lim_{m \to \infty} \langle P_{t,m} Q_{t,m}, P_{t,m} Q_{t,m} \rangle_a = 1$ and hence $\lim_{m \to \infty} \|P_{t,m} Q_{t,m}\|_a = 1$.

## Module Structure & Source Correspondence

Umbrella export: `Papers/arxiv_2607_07482.lean` (all declarations live inside `namespace Papers.arxiv_2607_07482`).

| Source Location (`arXiv:2607.07482v1`) | Mathematical Content | Lean Module & Key Declarations (`Papers.arxiv_2607_07482.*`) |
|:--- |:--- |:--- |
| Eq. `(1)` (lines 93–123) | Apolar inner product $\langle P, Q \rangle_a = (Q^\ast(D) P)(0) = \sum_\alpha \alpha! c_\alpha \overline{d_\alpha}$, apolar norm $\|f\|_a$, monomial orthogonality, sesquilinear uniqueness, and isometric univariate-to-multivariate coordinate embedding | `Papers/arxiv_2607_07482/ApolarBargmann.lean`: `MvPoly.apolarInner`, `MvPoly.apolarInner_eq_sum_support_left`, `MvPoly.apolarInner_eq_tsum`, `MvPoly.apolarNorm`, `MvPoly.apolarInner_monomial`, `MvPoly.eq_apolarInner_of_monomial_one`, `Poly.apolarInner`, `Poly.apolarNorm`, `Poly.apolarInner_aeval_X`, `Poly.apolarNorm_aeval_X` |
| Theorem 1 (lines 143–151) | Bargmann's Lebesgue integral representation $\langle P, Q \rangle_a = \pi^{-d} \int_{\mathbb{R}^d} \int_{\mathbb{R}^d} P(x + iy) \overline{Q(x + iy)} e^{-\lvert x\rvert^2 - \lvert y\rvert^2} \, dx \, dy < \infty$ | `Papers/arxiv_2607_07482/ApolarBargmann.lean`: `MvPoly.integrable_bargmannIntegrand`, `MvPoly.apolarInner_eq_bargmann_iteratedIntegral`, `MvPoly.apolarInner_eq_bargmann_prod_integral`, `Poly.integrable_bargmannIntegrand_complex`, `Poly.apolarInner_eq_bargmann_iteratedIntegral`, `Poly.apolarInner_eq_bargmann_complex_integral` |
| Lines 127–140 & line 85 | Exponential Taylor polynomials $P_{t,m}, Q_{t,m}$, non-homogeneity for $t \ne 0$ and $m \ge 1$, exact identity $\|P_{t,m}\|_a \|Q_{t,m}\|_a = \|P_{t,m}\|_a^2 = \sum_{k=0}^m t^{2k}/k!$, and limit $e^{t^2}$ as $m \to \infty$ | `Papers/arxiv_2607_07482/Counterexample.lean`: `Poly.expTaylorPos`, `Poly.expTaylorNeg`, `Poly.expTaylorPos_ne_monomial`, `Poly.not_isHomogeneous_aeval_X_expTaylorPos`, `Poly.apolarNorm_expTaylorPos_mul_apolarNorm_expTaylorNeg`, `Poly.apolarNorm_expTaylorPos_sq`, `Poly.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg` |
| Lines 153–160 & line 84 | Uniform convergence on compact subsets of $\mathbb{C}$ ($P_{t,m} \to e^{tz}$, $Q_{t,m} \to e^{-tz}$, $P_{t,m} Q_{t,m} \to 1$), Gaussian dominating bound $\lvert P_{t,m}(z)\rvert \le e^{\lvert t\rvert \lvert z\rvert}$, and Bargmann limit–integral interchange $\lim_{m \to \infty} \langle P_{t,m} Q_{t,m}, P_{t,m} Q_{t,m} \rangle_a = 1$ | `Papers/arxiv_2607_07482/Counterexample.lean`: `Poly.tendstoUniformlyOn_expTaylorPos`, `Poly.tendstoUniformlyOn_expTaylorNeg`, `Poly.tendstoUniformlyOn_expTaylorPos_mul_expTaylorNeg`, `Poly.norm_eval_expTaylorPos_le`, `Poly.tendsto_apolarInner_expTaylorPos_mul_expTaylorNeg_self`, `Poly.tendsto_apolarNorm_expTaylorPos_mul_expTaylorNeg_eq_one`, `Poly.eventually_apolarNorm_expTaylor_close` |
| Title (line 56) & lines 78–90 | Non-existence of any constant $C > 0$ satisfying $C \|P Q\|_a \ge \|P\|_a \|Q\|_a$ across $P_{t,m}, Q_{t,m}$ ($t > 0, m \ge 1$) or across non-homogeneous polynomials in $\mathbb{C}[z]$ and $\mathbb{C}[z_1, \dots, z_d]$ ($d \ge 1$) | `Papers/arxiv_2607_07482/Counterexample.lean`: `Poly.not_exists_bombieri_const_expTaylor`, `Poly.exists_expTaylor_apolarNorm_mul_lt`, `Poly.not_exists_degree_independent_bombieri_nonhomogeneous_polynomial`, `MvPoly.exists_nonhomogeneous_apolarNorm_mul_lt`, `MvPoly.not_exists_degree_independent_bombieri_nonhomogeneous`, `MvPoly.not_exists_degree_independent_bombieri` |
