# Zeros and Their Distribution for Leonardo Polynomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Muhammet Karagöz and Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials* (`arXiv:2610.14080v1`).

## Formalization Notes

Formalized source: Muhammet Karagöz and Nihal Özgür, *Zeros and Their Distribution for Leonardo Polynomials*, `arXiv:2610.14080v1` (`arxiv-zeros.tex`).

None.

## Source & Attribution

- **Title**: *Zeros and Their Distribution for Leonardo Polynomials*
- **Author(s)**: Muhammet Karagöz, Nihal Özgür
- **Copyright**: Copyright © 2026 Muhammet Karagöz, Nihal Özgür (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14080 (`arXiv:2610.14080v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, examples, and root-distribution results in `arXiv:2610.14080v1` (`arxiv-zeros.tex` and companion figures `le5.png`, `le8.png`, `le12.png`, `le47.png`, `le99.png`). Every theorem is proved under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Mapping

### Supporting Mathematical Infrastructure

- [`PaperLib/NumberTheory/FibonacciPolynomial/Leonardo.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/FibonacciPolynomial/Leonardo.lean): recursive definition of the Leonardo polynomials $\mathcal{L}_n(X)$ over arbitrary rings, the relation $\mathcal{L}_n(X) = 2 F_{n+1}(X) - 1$, evaluations at $0$ and $1$, binomial expansion, consecutive-parity difference $\mathcal{L}_{n+2}(X) - \mathcal{L}_n(X) = 2 X F_{n+2}(X)$, leading coefficient $2$ and degree $n + 1$ for $\mathcal{L}_{n+1}(X)$ (so $\mathcal{L}_n(X)$ has degree $n$ for $n \ge 1$), and Chebyshev, trigonometric, Binet, and hyperbolic representations (Sections 1–2).
- [`PaperLib/Analysis/SpecialFunctions/ComplexArcsin.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SpecialFunctions/ComplexArcsin.lean): principal complex inverse sine $\arcsin w = -i \mathrm{Log}(i w + \sqrt{1 - w^2})$, open-unit-disk right-half-plane geometry, right-inversion of $\sin$, periodicity-reflection characterization of $\sin z = \sin \alpha$, oddness, Schwarz reflection, real/imaginary axis specializations, holomorphy, and quantitative disk bounds $|\arcsin w| \le |w| / \sqrt{1 - |w|^2}$ and $|\arcsin w| \le 3/4$ for $|w| \le 3/5$.

### Paper Formalization (`Papers.arxiv_2610_14080`)

- [`Papers/arxiv_2610_14080.lean`](Papers/arxiv_2610_14080/): umbrella module re-exporting all paper modules.
- [`Papers/arxiv_2610_14080/Classification.lean`](Papers/arxiv_2610_14080/Classification.lean) — **Section 3 (Classification of the Zeros)**:
  - `one_le_eval_leonardoPoly_even`, `even_no_real_zero`: nonexistence of real zeros for $\mathcal{L}_{2m}$ ($m \ge 1$).
  - `derivative_eval_leonardoPoly_odd`, `strictMono_eval_leonardoPoly_odd`, `odd_real_zero_exists_unique`, `odd_real_zero_pos`, `odd_real_zero_simple`, `leonardoPosRoot`: existence, uniqueness, positivity, and simplicity of the unique positive real zero $\xi_n$ of $\mathcal{L}_n$ for odd $n$.
  - `leonardoPosRoot_lt_of_three_le`, `leonardoPosRoot_le_inv_succ`, `leonardoPosRoot_eq_inv_succ_iff`, `two_mul_sinh_log_goldenRatio_div_lt_leonardoPosRoot`, `tendsto_leonardoPosRoot_odd_zero`: two-sided bounds $2 \sinh(\log \varphi / (n + 1)) < \xi_n \le 1 / (n + 1)$ (with equality iff $n = 1$) and limit $\xi_{2m+1} \to 0$.
  - `leonardoPosRoot_add_two_lt`, `tendsto_succ_mul_leonardoPosRoot_odd`, `tendsto_leonardoPosRoot_div_lower_bound`: strict monotonicity $\xi_{n+2} < \xi_n$, asymptotic $(n + 1)\xi_n \to 2 \log \varphi$, and asymptotic sharpness of the lower bound.
  - `re_eval_leonardoPoly_odd_mul_I`, `odd_no_imaginary_zero`, `odd_no_zero_of_re_eq_zero`: absence of purely imaginary zeros for $\mathcal{L}_{2m+1}$.
  - `leonardoEvenImagParts`, `zeroSet_leonardoPoly_even`, `even_all_imaginary_zeros`, `even_zero_re_eq_zero_and_abs_im_lt_two`, `even_zero_simple`: complete characterization $\{\pm i \mu_1, \ldots, \pm i \mu_m\}$ with $0 < \mu_1 < \cdots < \mu_m < 2$ and simplicity of all $2m$ zeros of $\mathcal{L}_{2m}$.
  - `odd_remaining_zeros`: cardinality $2m$, nonvanishing of real and imaginary parts, and conjugate pairing with multiplicity for the remaining zeros of $\mathcal{L}_{2m+1}$.
- [`Papers/arxiv_2610_14080/FixedPointMethod.lean`](Papers/arxiv_2610_14080/FixedPointMethod.lean) — **Section 4 (A Fixed-Point Method for All Zeros)**:
  - `fpLambda`, `fpCenter`, `fpDisk`, `fpKappa`, `fpMap`, `fpIter`: branch parameters $\lambda_n = 1 / (2i^n)$, invariant disks $D_{n,k}$ of radius $1 / (n + 1)$ centered at $k \pi / (n + 1)$, contraction constant $\kappa_n = \sqrt{61} / (8(n + 1))$, and fixed-point maps $T_{n,k}$.
  - `eval_leonardoPoly_two_mul_I_ne_zero`, `eval_leonardoPoly_neg_two_mul_I_ne_zero`, `eval_leonardoPoly_two_mul_I_mul_cos_eq_zero_iff`, `sin_eq_fpLambda_mul_sin_iff_exists_fpMap`: nonvanishing at $\pm 2i$ and equivalence between $\mathcal{L}_n(2i \cos \theta) = 0$ and $\theta = T_{n,k}(\theta)$.
  - `norm_fpLambda_mul_sin_le`, `fpMap_mapsTo_fpDisk`, `fpMap_lipschitz_on_fpDisk`: self-mapping and $\kappa_n$-contraction on each disk $D_{n,k}$ ($1 \le k \le n$).
  - `fpFixedPoint`, `fpFixedPoint_mem_fpDisk`, `fpMap_fpFixedPoint`, `fpFixedPoint_unique`, `tendsto_fpIter_fpFixedPoint`, `norm_fpIter_sub_fpFixedPoint_le`: Banach fixed-point existence, uniqueness, geometric convergence, and a priori error estimates.
  - `fpZero`, `fpZero_injOn`, `eval_leonardoPoly_fpZero`, `leonardoPoly_zeroSet_eq_image_fpZero`, `leonardoPoly_rootMultiplicity_eq_one`, `tendsto_two_mul_I_mul_cos_fpIter`: pairwise distinctness, exhaustiveness, simplicity, and limit representation of all $n$ zeros $x_k = 2i \cos \theta_*^{(k)}$.
  - `fpFixedPoint_symm`, `fpZero_symm`, `fpZero_midpoint_pos_real`, `fpZero_even_neg`, `fpIter_center_symm`: reflection symmetry $\theta_*^{(n+1-k)} = \pi - \overline{\theta_*^{(k)}}$, conjugate pairing $x_{n+1-k} = \overline{x_k}$, midpoint positive real root for odd $n$, negation symmetry for even $n$, and preservation along central iterations.
  - `abs_re_le_of_eval_leonardoPoly_eq_zero`, `tendsto_max_abs_re_leonardoPoly_zero`: vertical strip localization $|\mathrm{Re}\, z| \le 2 \sinh(1 / (n + 1))$ and convergence of the maximum real-part magnitude to $0$.
  - `aposteriori_angle_error`, `aposteriori_root_error`, `aposteriori_root_error_lt_of_step_lt`: a posteriori angle and root error estimates with factor $2 \cosh(1 / (n + 1)) \frac{\kappa_n}{1 - \kappa_n}$.
- [`Papers/arxiv_2610_14080/NumericalExamples.lean`](Papers/arxiv_2610_14080/NumericalExamples.lean) — **Section 5 (Numerical Examples and Root Distributions)**:
  - `fpZero_midpoint_eq_leonardoPosRoot`, `fpZero_even_purely_imaginary`: bridge identities between the fixed-point branches and Section 3 root classifications.
  - `leonardoPoly_five_complex`, `fpLambda_five`, `fpKappa_five_eq`, `fpKappa_five_bounds`, `le5RealIter`, `fpMap_five_three_eq`, `fpIter_five_three_eq`, `fpZero_five_three_eq`, `leonardoPosRoot_five_bounds`, `le5_stopping_error_bound`, `le5_conjugate_pairs`, `le5_root_quadrants`: specialization to $\mathcal{L}_5$, real hyperbolic iteration on branch $k = 3$, ten-decimal enclosure of $\xi_5$, stopping-criterion bound ($< 3.95 \times 10^{-13}$), and quadrant localization of all five roots.
  - `leonardoPoly_eight_complex`, `fpLambda_eight`, `fpKappa_eight_eq`, `fpKappa_eight_bounds`, `fpIter_eight_center_im`, `fpFixedPoint_eight_im`, `le8_stopping_error_bound`, `le8_imaginary_pairs`: specialization to $\mathcal{L}_8$, real invariance of central iterates, stopping-criterion bound ($< 2.45 \times 10^{-13}$), and four symmetric purely imaginary root pairs with strict ordering.
  - `le12_root_distribution`, `le47_root_distribution`, `le99_root_distribution`: complete root-distribution, symmetry, simplicity, positive-root, and strip-concentration theorems for $\mathcal{L}_{12}$, $\mathcal{L}_{47}$, and $\mathcal{L}_{99}$.
