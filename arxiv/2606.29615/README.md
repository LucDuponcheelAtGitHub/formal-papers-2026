# A Characterization of the Cumulants as Continuous Moment-Based Statistics (`arXiv:2606.29615`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sofia de la Cerda, *A Characterization of the Cumulants as Continuous Moment-Based Statistics* (`arXiv:2606.29615`).

## Formalization Notes

- **Paper**: Sofia de la Cerda, *A Characterization of the Cumulants as Continuous Moment-Based Statistics*, `arXiv:2606.29615` (`https://arxiv.org/abs/2606.29615`).

None.

## Source & Attribution

- **Title**: *A Characterization of the Cumulants as Continuous Moment-Based Statistics*
- **Author(s)**: Sofia de la Cerda
- **Copyright**: Copyright © 2026 Sofia de la Cerda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29615 (`arXiv:2606.29615v2`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, and proofs in `arXiv:2606.29615` are formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external literature axioms (`megatheorem`s) and no unproved conjecture hypotheses:

- **Section 1 (Introduction & Statement of Main Theorem)**: local $C^n$ regularity and Taylor expansion $\log \mathbb{E}[e^{i t X}] = \sum_{\ell=1}^n \frac{(it)^\ell}{\ell!}\kappa_\ell(X) + o(t^n)$ for $X \in L^n(P)$, coefficient uniqueness, explicit formulas for $\kappa_1, \kappa_2, \kappa_3, \kappa_4$, agreement with MGF-based `ProbabilityTheory.cumulant` on the interior of `integrableExpSet`, Gaussian cumulant evaluations (including $\kappa_k = 0$ for $k \ge 3$), additivity under independence on $L^n(P)$, formal power series identity Eq. (1), mutual polynomial inversion between complete and logarithmic Bell polynomials (`momentCumulantEquiv`), and Theorem 1.1 in both measurable-function (`MemLp X n P`) and Banach-space (`Lp ℝ n P`) forms together with coefficient uniqueness (`∃! c : Fin n → ℝ`).
- **Section 2 (Previous Work)**: translation invariance of the second cumulant (`bellCumulant_two_add_const`); historical narrative references to 19th-century polynomial formulations and Mattner's infinite-moment topological theorem are expository context rather than proved claims of the paper.
- **Section 3 (The Hamburger Moment Problem)**: the truncated Hamburger moment theorem (`mem_momentSet_iff_exists_posSemidef` and explicit odd/even finite-extension form `mem_momentSet_iff_exists_fin_posSemidef`), length-two characterization $x_1^2 \le x_2$ with explicit order-4 Gaussian Hankel determinant $2(x_2 - x_1^2)^3$, and Proposition 3.2 proving that $\Omega_n$ contains an open neighborhood of $(1!, \dots, n!)$ (`exists_open_nhd_factorialTuple_subset_momentSet`, `factorialTuple_mem_interior_momentSet`).
- **Section 4 (The Hurwitz Product)**: Hurwitz binomial-convolution algebra, concrete 3-coordinate evaluation, truncated exponential generating function identity Eq. (2) (`coeff_truncEGF_mul`, `X_pow_dvd_truncEGF_mul_sub`), moments of independent sums, sub-semigroup closure of $\Omega_n$, and equivalence of independent-sum additivity with Hurwitz additivity on $\Omega_n$.
- **Section 5 (Linearization)**: the binomial-product coordinate map $\varphi : \mathbb{R}^n \to \mathbb{R}^n$, Proposition 5.1 establishing the group isomorphism `phiMulEquiv : Multiplicative (Fin n → ℝ) ≃* HurwitzGroup n` (and homeomorphism `phiHomeomorph`), Proposition 5.2 proving unique linear extension of continuous additive functions on additive sub-semigroups of $\mathbb{R}^n$ with nonempty interior (`existsUnique_linearMap_extension_of_subsemigroup` and `existsUnique_linearMap_eq_on_of_continuousOn_add`), and the divisor-sum linearization identity Eq. (5) (`logarithmicBellPoly_extendSeq_phi`).
- **Section 6 (Proof of Theorem 1.1)**: lower-triangular divisor-sum matrix `cumulantLinearMatrix` with diagonal entries $(\ell!)$ and positive determinant $\prod_{\ell=1}^n \ell!$, dual-space basis spanning (`span_logBellCompPhiLinear_eq_top`), proof of Theorem 1.1 (`exists_linearCombination_bellCumulant`, `existsUnique_linearCombination_bellCumulant`, `exists_linearCombination_lpBellCumulant`, `existsUnique_linearCombination_lpBellCumulant`), and intended-domain non-vacuity and sharpness witnesses on $(\mathbb{R}, \mathcal{N}(0, 1))$ (`exists_main_theorem_witness`).

Following standard probability-theoretic convention when realizing arbitrary Borel distributions on $\mathbb{R}$ and independent copies on an ambient probability space, results requiring realization of moment sequences on $(\Omega, P)$ assume `[StandardBorelSpace Ω] [IsProbabilityMeasure P] [NullSingletonClass P]`.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2606_29615`)

- `Papers/arxiv_2606_29615.lean` — Top-level umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2606_29615/Defs.lean` — Shared definitions and basic API (`extendSeq`, `momentTuple`, `momentSet`, `factorialTuple`, `bellCumulant`, `hurwitzMul`, `phi`).
- `Papers/arxiv_2606_29615/Cumulants.lean` — Section 1 characteristic-function cumulant expansion, independence additivity, Bell polynomial inversion, MGF cumulant bridge, and Gaussian cumulants.
- `Papers/arxiv_2606_29615/MomentSpace.lean` — Section 3 truncated Hamburger moment characterization of $\Omega_n$, length-two Gaussian realization, and open neighborhood of $(1!, \dots, n!)$ in $\Omega_n$.
- `Papers/arxiv_2606_29615/Hurwitz.lean` — Section 4 Hurwitz product algebra, truncated exponential generating polynomial congruence Eq. (2), independent sum moments, and sub-semigroup closure of $\Omega_n$.
- `Papers/arxiv_2606_29615/Linearization.lean` — Section 5 group isomorphism `phiMulEquiv` and homeomorphism `phiHomeomorph`, Cauchy linear extension on open-interior sub-semigroups, and divisor-sum linearization Eq. (5).
- `Papers/arxiv_2606_29615/MainTheorem.lean` — Section 6 triangular dual basis `cumulantLinearMatrix`, main characterization theorems (`MemLp` and `Lp` formulations with uniqueness), and concrete Gaussian non-vacuity and sharpness witnesses.

### Shared Library Prerequisite Leaves (`PaperLib/`)

- `PaperLib/Combinatorics/Enumerative/LogarithmicBell.lean` — Logarithmic Bell polynomials $\overline{B}_n$ over commutative $\mathbb{Q}$-algebras, formal logarithm generating series, triangular recurrence and mutual inversion with complete Bell polynomials, Hurwitz product, and binomial product series $\prod_{k=1}^n (1 + X^k)^{x_k}$ with divisor-sum formal logarithm.
- `PaperLib/Probability/Moments/TruncatedHamburger.lean` — Factorial Hankel congruence factorization and determinant $\prod_{m < N} (m!)^2$, Carathéodory–Tchakaloff finite-support reduction, Schmüdgen's truncated Hamburger moment theorem under standard Lean axioms, and independent realization on atomless standard Borel probability spaces.
