# Bergeron's Conjecture & A Tale of Two Binomial Coefficients

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Tewodros Amdeberhan and Matthias Beck**, *"Bergeron's Conjecture & A Tale of Two Binomial Coefficients"* (`arXiv:2607.04050`).

## Source & Attribution

- **Title**: *Bergeron's conjecture & a tale of two binomial coefficients*
- **Author(s)**: Tewodros Amdeberhan, Matthias Beck
- **Copyright**: Copyright © 2026 Tewodros Amdeberhan, Matthias Beck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.04050 (`arXiv:2607.04050v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, and theorems are proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture assumptions on any proved theorem:

- **Motivation: Gaussian polynomials, Vessenes' conjecture, and bounded box partitions (Section 1)**:
  - Coefficient-wise polynomial dominance `PolyCoeffLe` on `ℤ[X]` and the open problem predicates `BergeronConjecture` and `VessenesConjecture` (together with integer-quantified and Schur-basis coordinate characterizations).
  - Two-variable plethysm specialization $(h_n \circ h_k)(1, q) = \binom{n + k}{k}_q$, two-variable Schur polynomial specialization $s_\mu(1, X) = \sum_{m = r_1}^{r_0} X^m$ for two-row partitions $\mu = (r_0, r_1)$, and Bergeron's implication `VessenesConjecture → BergeronConjecture`.
  - The $q = 1$ binomial inequality $\binom{a + d}{a} \le \binom{b + c}{b}$ (and strict inequality $\binom{a + d}{a} < \binom{b + c}{b}$) for integers $1 \le a < b < c < d$ satisfying $a d = b c$, together with the bounded Young-diagram box interpretation `#(BoxDiagram a d) ≤ #(BoxDiagram b c)`.
- **First proof: real-top binomial coefficients and logarithmic differentiation (Section 2)**:
  - Equivalence between `Ring.choose x n`, `(descPochhammer ℝ n).eval x / n!`, and Euler's Gamma-binomial `Real.gammaChoose x n`.
  - Analysis of the product and binomial ratios $f(\beta)$ (`prodRatio`), $R(a, b, \beta)$ (`binomRatio`), and auxiliary quadratic $g(\beta) = (\beta + 1)(\beta b + 1) - \beta a - b$ (`auxQuad`), establishing strict positivity of $\frac{d}{d\beta}\log f(\beta)$ and strict monotonicity of $f(\beta)$ and $R(a, b, \beta)$ on $[1, \infty)$.
  - The real-parameter inequality $\binom{a + \beta b}{a} \le \binom{b + \beta a}{b}$ for integers $1 \le a < b$ and real $\beta \ge 1$ (strict for $\beta > 1$), the real-top Chu–Vandermonde identity, and the specialization $\beta = d / b = c / a$ yielding the $q = 1$ inequality.
- **Second proof: Euler's Gamma and digamma concavity (Section 3)**:
  - Logarithmic Gamma-binomial function $F_\theta(x) = \log \binom{x + \theta / x}{x}_\Gamma$ (`logGammaBinom`), its log-Gamma decomposition, and its derivative formula in terms of `Real.digamma`.
  - Secant-slope monotonicity deduced from strict concavity of `Real.digamma` on $(0, \infty)$, proving monotonicity (and strict monotonicity) of $F_\theta$ on $(0, \sqrt{\theta}]$ for every real $\theta > 0$, and yielding the second proof of the $q = 1$ inequality via $\theta = a d = b c$.
- **Combinatorial double-counting proof for integer multiples (Section 4)**:
  - Euclidean division decomposition $b = n a + r$ ($n \ge 1$, $0 \le r < a$) and exact cardinality rewrites for $|U|$, $|V|$, $|S|$, and $|B \cup V|$.
  - Explicit finite incidence family `linkedPairs U V a m` of pairs $(A, B) \in \mathcal{A} \times \mathcal{B}$ with $A \cap U \subseteq B$ on disjoint finite sets $U, V$, exact $\mathcal{B}$-side fiber count, and $\mathcal{A}$-side fiber lower bound.
  - Double-counting proof of the base case $\beta = 2$ and inductive proof of $\binom{a + \beta b}{a} \le \binom{b + \beta a}{b}$ for all integers $1 \le a < b$ and $\beta \ge 2$ (extended to $\beta \ge 1$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2607.04050`) | Lean Module | Key Declarations (`namespace Papers.arxiv_2607_04050`) |
|:--- |:--- |:--- |
| Umbrella & intended-domain benchmarks | `Papers/arxiv_2607_04050.lean` | `benchmark_q_eq_one_two_three_four_six`, `benchmark_real_choose_half_step`, `benchmark_logGammaBinom_twelve`, `benchmark_combinatorial_beta_three` |
| §1 Introduction (`bconjecture`, `Vessenes`, `thm:q=1_case`) & §2 First Proof (`real_case`, Chu–Vandermonde) | `Papers/arxiv_2607_04050/RealProof.lean` | `PolyCoeffLe`, `BergeronConjecture`, `VessenesConjecture`, `eval_hsymmPlethysm_fin_two_one_left`, `aeval_schurPoly_fin_two_one_X_eq_sum_Icc`, `bergeronConjecture_of_vessenesConjecture`, `prodRatio`, `binomRatio`, `auxQuad`, `strictMonoOn_binomRatio`, `real_choose_add_mul_ge`, `int_real_choose_add_mul_ge`, `real_choose_add_eq_sum`, `choose_add_ge_of_mul_eq`, `int_choose_add_ge_of_mul_eq`, `card_boxDiagram_ge_of_mul_eq` |
| §3 Second Proof: the effect of $\Gamma$ (`q=1_thr_gamma` and second deduction of `thm:q=1_case`) | `Papers/arxiv_2607_04050/GammaProof.lean` | `logGammaBinom`, `gammaChoose_add_div_pos`, `logGammaBinom_eq_log_Gamma`, `hasDerivAt_logGammaBinom`, `deriv_logGammaBinom_eq`, `digamma_secant_slope_le`, `monotoneOn_logGammaBinom_Ioc`, `strictMonoOn_logGammaBinom_Ioc`, `choose_add_ge_of_mul_eq_via_gamma`, `int_choose_add_ge_of_mul_eq_via_gamma` |
| §4 Some Combinatorics (`sec:combin1`, `lemma1`, and general integer $\beta \ge 2$ theorem) | `Papers/arxiv_2607_04050/Combinatorics.lean` | `div_add_mod_decomposition`, `familyA`, `familyB`, `linkedPairs`, `card_fiber_familyB`, `card_linkedPairs_eq`, `card_fiber_familyA`, `le_card_linkedPairs`, `choose_add_two_mul_ge`, `int_choose_add_two_mul_ge`, `choose_add_nat_mul_ge`, `int_choose_add_int_mul_ge` |

See `## Formalization Notes` (`None.`).
