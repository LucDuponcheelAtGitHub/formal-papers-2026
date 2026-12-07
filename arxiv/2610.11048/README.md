# Revisiting Positive Exponent Power Weighted Stein--Weiss Inequalities in $L^1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Wen Qi Zhang
- **Source**: `arXiv:2610.11048v1` (`Nececessity_paper_v9.2.tex`)
- **Lean Entrypoint**: `Papers.arxiv_2610_11048`

## Source & Attribution

- **Title**: *Revisiting Positive Exponent power weighted Stein-Weiss inequalities in $L^1$*
- **Author(s)**: Wen Qi Zhang
- **Copyright**: Copyright © 2026 Wen Qi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.11048 (`arXiv:2610.11048`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This formalization covers all definitions, lemmas, propositions, and theorems in the compiled
source paper `Nececessity_paper_v9.2.tex` (`arXiv:2610.11048`), characterizing positive-exponent
power-weighted $L^1$ Stein--Weiss inequalities
$$\left(\int_{\mathbb{R}^n} |x|^b |\mathcal{I}_\lambda f(x)|^q\,dx\right)^{1/q} \lesssim \int_{\mathbb{R}^n} |x|^a |f(x)|\,dx$$
for Riesz potentials $\mathcal{I}_\lambda f(x) = \int_{\mathbb{R}^n} |x - y|^{\lambda - n} f(y)\,dy$
on smooth compactly supported scalar functions and Banach-space-valued vector fields
$f \in C_c^\infty(\mathbb{R}^n, E)$.

All proofs are carried out unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) and introduce no external axioms. Cited external
inputs from the paper—specifically the technical reduction lemma (Lemma `technical_reduction`),
linear independence and even-exponent $|\xi|^\lambda$ factorization of Riesz kernel partial
derivatives (Lemma `linear_independence`, established via Hobson's differentiation theorem),
and the generic-case sufficiency (Theorem `newSW`)—are proved directly in Lean.

### Main Results

1. **Generic-case characterization (Theorem `newSW`)**:
   For $n \ge 2$, $0 < \lambda < n$, $a > 0$ with $a \notin \mathbb{N}$, $q \in [1, \frac{n}{n-\lambda})$,
   and $\frac{n+b}{q} = n - \lambda + a$, if either $\lambda$ is not an even integer or
   $\lfloor a \rfloor < \lambda$, then the weighted $L^1 \to L^q$ Stein--Weiss inequality holds
   if and only if $f \in C_c^\infty(\mathbb{R}^n, E)$ satisfies the vanishing moment condition
   $\int_{\mathbb{R}^n} x^\gamma f(x)\,dx = 0$ for all $|\gamma| \le \lfloor a \rfloor$.
2. **Even-integer characterization (Theorem `newSW_even`)**:
   When $\lambda = 2k$ ($k \ge 1$) is a positive even integer and $\lfloor a \rfloor \ge \lambda$,
   the weighted $L^1 \to L^q$ Stein--Weiss inequality holds if and only if $f$ is orthogonal to
   all homogeneous $k$-polyharmonic polynomials ($\Delta^k h = 0$) of degree $\ell \le \lfloor a \rfloor$.
3. **Non-vacuity and separation witnesses**:
   On $\mathbb{R}^3$, the Laplacian $\Delta \varphi$ of a radial smooth bump function satisfies the
   polyharmonic moment condition and Stein--Weiss bound for $\mathcal{I}_2$ ($a = 5/2$, $q = 2$,
   $b = 4$), while violating the degree-$2$ vanishing moment condition and failing the Stein--Weiss
   bound for the non-even exponent $\lambda = 3/2$ ($a = 5/2$, $q = 3/2$, $b = 3$).

## Source-to-Lean Mapping

| Source item | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Intro Riesz potential $\mathcal{I}_\lambda$ | `Prelims.lean` | `Papers.arxiv_2610_11048.IsSmoothCompactSupp`, `Papers.arxiv_2610_11048.rieszPotentialReal`, `Papers.arxiv_2610_11048.powerWeightedLpNorm` |
| Theorem `newSW` | `Main.lean` | `Papers.arxiv_2610_11048.newSW`, `Papers.arxiv_2610_11048.newSW_iff`, `Papers.arxiv_2610_11048.newSW_scalar` |
| Theorem `newSW_even` | `Main.lean` | `Papers.arxiv_2610_11048.newSW_even`, `Papers.arxiv_2610_11048.newSW_even_iff`, `Papers.arxiv_2610_11048.newSW_even_scalar`, `Papers.arxiv_2610_11048.newSW_even_of_even_int` |
| Definition `cocancel_defn` & $\mathrm{div}$ example | `Cocanceling.lean` | `Papers.arxiv_2610_11048.HomogDiffOperator`, `Papers.arxiv_2610_11048.HomogDiffOperator.IsCocanceling`, `Papers.arxiv_2610_11048.divOperator`, `Papers.arxiv_2610_11048.isCocanceling_divOperator`, `Papers.arxiv_2610_11048.partialZeroOperator` |
| Proposition `necessity_mean_0` | `Necessity.lean` | `Papers.arxiv_2610_11048.necessity_mean_0_generic`, `Papers.arxiv_2610_11048.necessity_mean_0_even`, `Papers.arxiv_2610_11048.necessity_mean_0`, `Papers.arxiv_2610_11048.necessity_mean_0_scalar` |
| Lemma `equiv` | `Cocanceling.lean` | `Papers.arxiv_2610_11048.equiv_tfae`, `Papers.arxiv_2610_11048.momentPoly_eq_mul_normSq_pow_iff`, `Papers.arxiv_2610_11048.polyharmonic_integral_iff_ker_laplacian_le_ker_diffOp`, `Papers.arxiv_2610_11048.polyharmonicMomentCond_iff_momentPoly` |
| Lemma `Error_term_lemma` | `KernelApprox.lean` | `Papers.arxiv_2610_11048.rieszTaylorKernel`, `Papers.arxiv_2610_11048.error_term_lemma` |
| Lemma `asymptotic_L^q` | `KernelApprox.lean` | `Papers.arxiv_2610_11048.powerWeightedLpNorm_rieszTaylorKernel_le`, `Papers.arxiv_2610_11048.asymptotic_Lq_bound`, `Papers.arxiv_2610_11048.asymptotic_Lq_bound_sSup` |
| Lemma `linear_independence` | `Necessity.lean` | `Papers.arxiv_2610_11048.linear_independence_generic`, `Papers.arxiv_2610_11048.linear_independence_even`, `Papers.arxiv_2610_11048.linear_independence` |
| Proposition `suff_prop` | `Sufficiency.lean` | `Papers.arxiv_2610_11048.suff_prop`, `Papers.arxiv_2610_11048.suff_generic` |
| Lemma `technical_reduction` | `Sufficiency.lean` | `Papers.arxiv_2610_11048.technicalReductionH`, `Papers.arxiv_2610_11048.technical_reduction` |
| Non-vacuity & separation witnesses | `Main.lean` | `Papers.arxiv_2610_11048.witness_newSW_even_polyharmonicMomentCond`, `Papers.arxiv_2610_11048.witness_newSW_even_satisfies_SW`, `Papers.arxiv_2610_11048.witness_newSW_even_not_vanishingMomentCond`, `Papers.arxiv_2610_11048.witness_newSW_generic_fails_for_non_even` |
