# Tail Criteria, No-Go Audits, and Apéry-Type Certificate Obstructions for the Irrationality of $e+\pi$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Tail Criteria, No-Go Audits, and Apéry-Type Certificate Obstructions for the Irrationality of e+π*
- **Author(s)**: Runlong Yu
- **Copyright**: Copyright © 2026 Runlong Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.17303 (`arXiv:2606.17303v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers every compiled mathematical definition, proposition, lemma, theorem, corollary, algebraic identity, and continued-fraction certification in `arXiv:2606.17303v1` (`e_plus_pi_no_go_audit_with_figure.tex`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Transcendence disjunction** (Section 1.1, Proposition 1.1): at least one of $e + \pi$ and $e \pi$ is transcendental over $\mathbb{Q}$.
- **Apéry-type certificate framework and arithmetic obstruction filters** (Section 2, Definition 2.1, Lemma 2.2; Section 5, Lemma 5.1, Corollary 5.2; Section 6.2): integer linear forms $L_n = A_n(e + \pi) + B_n$ with $0 < |L_n| \to 0$ imply $e + \pi \notin \mathbb{Q}$; denominator clearing for rational forms $\Lambda_n = \alpha_n(e + \pi) + \beta_n$; no-go subsequence filter; crossed-approximation linear form identity; and a concrete non-vacuity witness on $e$.
- **Factorial tail criteria** (Section 3, Equations (4)–(6), Theorems 3.1, 3.3, 3.4, Lemma 3.2, Corollary 3.5): properties of the scaled exponential remainder $\rho_N = N!(e - \sum_{k=0}^N 1/k!)$, equivalence of $e + \pi \in \mathbb{Q}$ with the eventual ceiling recurrence $\lceil (N+1)!\pi \rceil = (N+1)\lceil N!\pi \rceil - 1$, factorial-Cantor digit extraction $d_n(\pi) = n - 2$ eventually, eventual divisibility $N \mid Q_N$ and eventual constancy of $Q_N / N!$ for $Q_N = \lceil N!\pi \rceil + \lfloor N!e \rfloor$, and the contrapositive infinitely-often failure characterization of $e + \pi \notin \mathbb{Q}$.
- **Mixed integral certificates and Rodrigues polynomials** (Section 4, Lemma 4.1, Proposition 4.2, Corollary 4.3, Definition 4.4; Section 6.5): integration-by-parts identity $\int_0^1 P(x)e^x\,dx = A(P)e - S_P(0)$, mixed kernel identity $\int_0^1 K_P(x)\,dx = A(P)(e + \pi) - S_P(0)$, derivative corrections, kernel certificate families, and coefficient integrality of $\frac{1}{n!} \frac{d^n}{dx^n}[x^n(1-x)^n R(x)^n]$ for $R \in \mathbb{Z}[X]$.
- **Primitive reduction, continued-fraction shadows, and degree-14 certification** (Section 7, Definition 7.1, Section 7.2, Appendices A–D): coprime primitive reduction $(A_0, B_0) = (A/g, B/g)$ with $g = \gcd(A, B)$, convergents and intermediate convergents (semiconvergents) of `GenContFract.of`, rigorous rational interval enclosures $\frac{159664}{27247} < e + \pi < \frac{219423}{37445}$ from the $17$-th factorial tail bound for $e$ and Machin's arctangent formula for $\pi$, and certification that the degree-$14$ candidate $(245223, 1436976) = 9 \cdot (27247, 159664)$ reduces to the $8$-th convergent of $e + \pi$.

Note on bounded experimental audit summaries: Sections 6.1, 6.3, 6.4, 7.3, and Appendix C of the preprint summarize finite numerical lattice searches over low-degree polynomial bases and record empirical candidate counts ($145$ raw records, $133$ primitive records); as explicitly stated in Section 1.2 and Appendix C of the preprint, those computational findings are bounded experimental records rather than universal mathematical theorems, and are therefore outside the scope of the Lean theorem statements.

## Module Structure

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2606_17303.Certificate`](Papers/arxiv_2606_17303/Certificate.lean) | Sections 1.1, 2, 5, 6.2 | `transcendental_rat_exp_add_pi_or_mul`, `aperyLinearForm`, `IsAperyCertificateFor`, `IsAperyCertificate`, `irrational_of_isAperyCertificateFor`, `irrational_exp_add_pi_of_isAperyCertificate`, `isAperyCertificateFor_exp_one`, `denominatorClearedForm_eq`, `isAperyCertificateFor_of_denominatorClearing`, `isAperyCertificate_of_eventually_cleared`, `not_exists_subseq_isAperyCertificate_of_no_small_cleared`, `crossedApproxLinearForm_eq` |
| [`Papers.arxiv_2606_17303.FactorialTail`](Papers/arxiv_2606_17303/FactorialTail.lean) | Section 3 (3.1–3.4) | `expPartialSum`, `expTail`, `scaledExpTail`, `hasSum_scaledExpTail`, `scaledExpTail_pos`, `scaledExpTail_lt_one`, `scaledExpTail_succ`, `piFactorialCeil`, `not_irrational_exp_add_pi_iff_ceiling_recurrence`, `factorialDigit`, `factorialDigit_eq_of_expansion`, `not_irrational_exp_add_pi_iff_factorialDigit`, `expFactorialFloor`, `platformSeq`, `not_irrational_exp_add_pi_iff_platform_dvd`, `not_irrational_exp_add_pi_iff_platform_div_factorial_eventually_const`, `irrational_exp_add_pi_iff_tail_failures` |
| [`Papers.arxiv_2606_17303.MixedKernel`](Papers/arxiv_2606_17303/MixedKernel.lean) | Sections 4, 6.5 | `alternatingDerivPoly`, `alternatingDerivEval`, `kernelCoeff`, `integral_poly_mul_exp`, `mixedKernel`, `integral_mixedKernel`, `integral_mixedKernel_add_deriv`, `IsKernelCertificateFamily`, `irrational_exp_add_pi_of_isKernelCertificateFamily`, `dividedDeriv`, `map_dividedDeriv_eq_inv_factorial_smul_iterate_deriv`, `rodriguesPoly`, `map_rodriguesPoly_eq` |
| [`Papers.arxiv_2606_17303.CFShadow`](Papers/arxiv_2606_17303/CFShadow.lean) | Section 7, Appendices A–D | `primitiveNum`, `primitiveDen`, `primitive_gcd_eq_one`, `aperyLinearForm_eq_gcd_mul_primitive`, `subLinearForm_eq_gcd_mul_primitive`, `IsConvergentOf`, `IsIntermediateConvergentOf`, `IsCFShadowFor`, `IsCFShadow`, `exp_add_pi_gt_convergent8`, `exp_add_pi_lt_cylinder8`, `exp_add_pi_decimal_bounds`, `degree14_linearForm_bounds`, `convs_eight_eq_of_cylinder`, `degree14_primitive_reduction`, `isCFShadow_degree14_candidate` |
