# Cesàro Means along Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Ushangi Goginava**, *"Cesàro Means along Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points"*, `arXiv:2608.14008v1`.

## Formalization Notes

None. See `## Formalization Notes`.

## Source & Attribution

- **Title**: *Cesàro Means along Polynomial Subsequences of Fourier Partial Sums at Lebesgue Points*
- **Author(s)**: Ushangi Goginava
- **Copyright**: Copyright © 2026 Ushangi Goginava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.14008v1 (`arXiv:2608.14008v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete formalization of `arXiv:2608.14008` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external megatheorem axioms, and zero conditional open-conjecture hypotheses. All paper-specific declarations are placed under `namespace Papers.arxiv_2608_14008`.

Given $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ (`AddCircle (2 * Real.pi)`), fractional Cesàro order $0 < \alpha \le 1$, an integer-valued polynomial $P \in \mathrm{Int}(\mathbb{Z}) \subseteq \mathbb{Q}[X]$ (`Polynomial.intValued ℤ ℚ`) of degree $r \ge 2$ with positive leading coefficient, and a sequence $a = (a_k)_{k \ge 1}$ of positive integers strictly increasing on $[1, \infty)$ such that $a_k = P(k)$ for all sufficiently large $k$, the main theorem proves that for every $f \in L^1(\mathbb{T})$ and every Lebesgue point $x \in \mathbb{T}$ of $f$,

$$\sigma_{N,\alpha}^a f(x) := \frac{1}{A_{N-1}^\alpha} \sum_{k=1}^N A_{N-k}^{\alpha-1} S_{a_k} f(x) \longrightarrow f(x) \qquad (N \to \infty).$$

In particular, taking $P(X) = X^r$ ($a_k = k^r$, $r \ge 2$) resolves both questions posed by Zalcwasser (1936) in stronger pointwise Lebesgue-point form as well as almost everywhere on $\mathbb{T}$. Note that eventual equality $a_k = P(k)$ with an integer sequence already forces $P \in \mathrm{Int}(\mathbb{Z})$ (`mem_intValued_of_eventually_natCast_eq_eval`); both the sequence-first formulation (`tendsto_cesaroSubseqMean_of_isLebesguePoint`) and the direct integer-valued polynomial formulation (`exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued`) are proved alongside their equivalence (`mem_intValued_iff_exists_strictMonoOn_pos_eventually_eq`).

## Module Guide & Source Correspondence

- **Umbrella**: `Papers/arxiv_2608_14008.lean` (`Papers.arxiv_2608_14008`)
- **`CesaroKernel.lean`** (Section 1 & Section 2 preliminaries, Eqs. `(2.1)`–`(2.3)`):
  - Haar/Lebesgue integrability equivalence on `AddCircle (2 * Real.pi)` and explicit integral/exponential formulas for Fourier coefficients (`fourierCoeff_eq_neg_pi_pi_integral`) and symmetric partial sums (`circlePartialSum_coe_eq_sum_exp`).
  - Generalized Cesàro binomial numbers `cesaroNum β n = Ring.choose (n + β) n`, parallel summation identity `sum_cesaroNum_sub_one` (Eq. `(2.1)`), first-difference identity `cesaroNum_sub_one_sub_succ`, antitonicity `cesaroNum_sub_one_antitone`, and two-sided $(n + 1)^\beta$ bounds `exists_pos_cesaroNum_bounds` / `isTheta_cesaroNum` (Eq. `(2.2)`).
  - Subsequential $(C, \alpha)$ means `cesaroSubseqMean`, Lebesgue points `IsLebesguePoint` (with continuity criterion `IsLebesguePoint.of_continuousAt` and Lebesgue differentiation `ae_isLebesguePoint`), symmetric difference `symmDiff`, cumulative norm integral `symmDiffIntegral` (`IsLebesguePoint.symmDiffIntegral_isLittleO`), subsequential kernel `cesaroSubseqKernel`, and the Dirichlet-type integral representation `cesaroSubseqMean_sub_eq_integral_kernel` (Eq. `(2.3)`).
- **`WeylEstimate.lean`** (Section 2, Lemma 2, Eq. `(2.4)`):
  - Unconditional proof of the uniform polynomial Weyl / van der Corput exponential-sum bound `exists_polynomial_weyl_estimate` for real polynomials $Q$ of degree $r \ge 2$ and leading coefficient $c t$ ($c \ne 0$, $0 < t \le 1$), built from a discrete Kusmin–Landau first-difference bound for the quadratic base case $r = 2$ and inductive Weyl–van der Corput $A$-process differencing for $r \ge 3$, with constants uniform in all lower-order coefficients of $Q$.
  - Concrete quadratic specialization `exists_quadratic_weyl_estimate` and Gauss-sum cancellation benchmark `norm_quadratic_weyl_sum_benchmark`.
- **`MajorantCriterion.lean`** (Section 2, Lemma 3, Eqs. `(2.5)`–`(2.11)`):
  - Near-zero Dirichlet quotient and kernel bounds (`abs_dirichlet_quotient_le`, `abs_cesaroSubseqKernel_le`, `norm_integral_small_cesaroSubseqKernel_le`), integration by parts for locally absolutely continuous antitone majorants $M_N$ against $\Phi_x$ (`norm_integral_middle_cesaroSubseqKernel_le`), Riemann–Lebesgue and $(C, \alpha)$ Toeplitz tail convergence (`tendsto_cesaroSubseq_toeplitz`, `tendsto_integral_tail_cesaroSubseqKernel`), and the Lebesgue-point majorant convergence theorem `tendsto_cesaroSubseqMean_of_majorant`.
- **`KernelMajorant.lean`** (Section 2, Proof of Theorem 1, Eqs. `(2.12)`–`(2.17)`):
  - Normalized Cesàro-weighted polynomial exponential-sum bound `exists_cesaro_polynomial_exp_sum_bound` (Eq. `(2.13)`) via reflected partial Weyl sums (Eq. `(2.14)`), summation by parts, and fractional power-sum estimates (Eq. `(2.15)`).
  - Prefix discrepancy estimate and subsequential kernel bound `exists_cesaroSubseqKernel_bound` (Eq. `(2.16)`), explicit majorant `polyCesaroMajorant` (Eq. `(2.17)`), and full verification of all majorant hypotheses on $(0, 1]$ (`exists_polyCesaroMajorant_package`).
- **`MainTheorem.lean`** (Section 1, Theorem 1, Eq. `(1.1)`, Zalcwasser corollaries, and witness):
  - Integer-valued polynomial sequence equivalences `mem_intValued_of_eventually_natCast_eq_eval`, `exists_strictMonoOn_pos_eventually_eq_of_mem_intValued`, and `mem_intValued_iff_exists_strictMonoOn_pos_eventually_eq`.
  - Main pointwise convergence theorems `tendsto_cesaroSubseqMean_of_isLebesguePoint` and `exists_seq_and_tendsto_cesaroSubseqMean_of_mem_intValued`, almost-everywhere corollary `ae_tendsto_cesaroSubseqMean`, Zalcwasser power-subsequence corollaries `tendsto_cesaroSubseqMean_pow_of_isLebesguePoint` and `ae_tendsto_cesaroSubseqMean_pow`, Zalcwasser's 1936 square-subsequence theorem `tendsto_zalcwasser_sq_of_isLebesguePoint` and `ae_tendsto_zalcwasser_sq` (Eq. `(1.1)`), real-valued $L^1(\mathbb{T})$ corollaries `tendsto_re_cesaroSubseqMean_of_real` and `ae_tendsto_re_cesaroSubseqMean_of_real`, and the concrete non-degenerate intended-domain joint inhabitation witness `exists_intended_domain_witness`.

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2608_14008
lake exe axioms --module Papers.arxiv_2608_14008
```
