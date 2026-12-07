# Formalization of `arXiv:2609.09506`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Filip Bělík, Akil Narayan, and John Turnage, *"Constructive Tchakaloff results and well-conditioned quadrature through randomized least squares"* (`arXiv:2609.09506`).

## Source & Attribution

- **Title**: *Constructive Tchakaloff results and well-conditioned quadrature through randomized least squares*
- **Author(s)**: Filip Bělík, Akil Narayan, John Turnage
- **Copyright**: Copyright © 2026 Filip Bělík, Akil Narayan, John Turnage (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.09506 (`arXiv:2609.09506v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- **Mathematical scope**: Formalizes all compiled definitions, lemmas, propositions, theorems, corollaries, and analytical examples across `article.tex`, `preliminaries.tex`, `ls.tex`, `ls-positive-weights.tex`, `caratheodory.tex`, `subspaces.tex`, and `lemmas.tex`. Section 6 (`examples.tex`) reports numerical Julia Monte Carlo experiments (`QuadGK.jl`) and plots on a modified Hermite/singular basis (while the general mixture bound $Q_\theta \le N/\theta$ is formalized in [`Admissibility.lean`](Papers/arxiv_2609_09506/Admissibility.lean)), and Sections 7–8 (`reproducibility.tex`, `conclusion.tex`) contain software reproducibility disclosures and future-work discussion.
- **Source discrepancies & sharp repairs**: Two minor source statement discrepancies (in Lemma 26 / Appendix A.2 and the Quantitative Sample Complexity Lemma / Appendix B.1) are disproved via explicit counterexamples and proved in sharply repaired form under standard Lean axioms; see [Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean).

## Module Map

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [`Papers/arxiv_2609_09506.lean`](Papers/arxiv_2609_09506/) | Root export | Public import umbrella for all modules below |
| [`Setup.lean`](Papers/arxiv_2609_09506/Setup.lean) | `preliminaries.tex` (`sec:preliminaries`–`eq:induced_measure`) | Orthonormal trial space $V$, Christoffel function $k$, sampling density $\tau^2$, sampling parameter $Q$, induced measure $\rho_{\mathrm{ind}}$ |
| [`Quadrature.lean`](Papers/arxiv_2609_09506/Quadrature.lean) | `preliminaries.tex` (`sssec:preliminaries-quadrature`), `lemmas.tex` (`lemma:lebesgue`) | Quadrature functional $\mathcal{Q}_M$, weighted norm $\|\cdot\|_{\infty,\mathsf{W}}$, condition number $\kappa_{\mathsf{W}}$, weighted Lebesgue inequality |
| [`Functional.lean`](Papers/arxiv_2609_09506/Functional.lean) | `preliminaries.tex` (`sssec:preliminaries-L`, `ssec:quadrature` real/conj), `lemmas.tex` (`app:real-preserving-representer`, `lem:integral-representer`) | Riesz representer $L$, dual norm $\|\mathcal{L}\|_{V^*} = \|\boldsymbol{\ell}\|_2$, conjugation closure $V_{\mathbb{R}}$ and $\widetilde{V}$, real orthonormal bases, real-preserving and nonnegative pairs |
| [`Admissibility.lean`](Papers/arxiv_2609_09506/Admissibility.lean) | `preliminaries.tex` (`ssec:weight-approximation`–`ssec:reference-weight-concentration`, `sssec:mixture-sampling`), `lemmas.tex` (`app:mixed-sampling-relative-admissibility`) | Reference weight $\omega_{\mathcal{L},\rho}$, $\cos\gamma$, $A_{\mathcal{L},\rho}$, relative/absolute admissibility, sub-exponential Orlicz concentration $\mathsf{K}_{\mathcal{L},\rho,\mathsf{W}}$, mixture sampling |
| [`LeastSquares.lean`](Papers/arxiv_2609_09506/LeastSquares.lean) | `ls.tex` (`sec:ls`), `lemmas.tex` (`app:Real-ls-weights`) | Empirical Gramian $\mathbf{G}^{(M)}$, normal equations, LS weights, exactness on $V$, weight reality (`lemma:real-ls-weights`), reference rule $\mathcal{Q}_M^{\mathrm{ref}}$, SLLN weight asymptotics (`lemma:wm-asymptotic`) |
| [`Pruning.lean`](Papers/arxiv_2609_09506/Pruning.lean) | `caratheodory.tex` (`subsec:reduced`), `lemmas.tex` (`app:caratheodory`) | Vandermonde moment equivalence, Carathéodory–Steinitz positive pruning (`thm:caratheodory`), stability of pruned rules, algebraic pruning over arbitrary fields, complex & conjugate-symmetry pruning (`cor:caratheodory_complex`) |
| [`Subspaces.lean`](Papers/arxiv_2609_09506/Subspaces.lean) | `subspaces.tex` (`app:subspaces`), `preliminaries.tex` (`sssec:admissibility-comparison`) | Lemma 24, repaired Lemma 26 (+ finite zeros), Lemma 28, isolated singularity (`ex:singularity`), Freud exponential tails (`ex:freud`), separation witness (`c x^\beta`) |
| [`Concentration.lean`](Papers/arxiv_2609_09506/Concentration.lean) | `ls-positive-weights.tex` (`sec:posls`–`subsec:finite-sample-weight-approximation`), `lemmas.tex` (`app:G-chernoff`), `preliminaries.tex` (`thm:finite-sample-weight-approximation`) | Matrix Chernoff (`lemma:G-chernoff`), inverse Gramian concentration (`lemma:F-chernoff`), deterministic weight perturbation, good-node window (`lemma:admissible-M-window`), finite-sample weight approximation (`thm:finite-sample-weight-approximation`) |
| [`Stability.lean`](Papers/arxiv_2609_09506/Stability.lean) | `ls-positive-weights.tex` (ll. 604–1009), `preliminaries.tex` (`thm:stable-intermediate-rule`–`thm:l2-tchakaloff-conjugate`) | Positive intermediate rule, condition-number reduction, Orlicz–Bernstein empirical concentration, stable intermediate rule & Lebesgue consequence, constructive generalized Tchakaloff theorems, joint `[0, 1]` witnesses |
| [`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean) | `subspaces.tex:125-140`, `preliminaries.tex:684-706`, `lemmas.tex:4-67` | Counterexamples and sharp repairs for Lemma 26 (Appendix A.2) and the Quantitative Sample Complexity Lemma (Appendix B.1) |
| [Formalization Notes](#formalization-notes) | — | Detailed notes on source statement discrepancies and repairs |

## Key Formalized Results

All public declarations live in `namespace Papers.arxiv_2609_09506`:

- **Weighted Lebesgue & Condition-Number API** ([`Quadrature.lean`](Papers/arxiv_2609_09506/Quadrature.lean)): `lebesgue_ineq` (Lemma 30), `quadCondNum_le_sum_div`, `quadCondNum_eq_sum_div_of_injective`, `quadCondNum_one_eq_of_nonneg`.
- **Riesz Representation & Real Subspace Structure** ([`Functional.lean`](Papers/arxiv_2609_09506/Functional.lean)): `rieszRep_pairing`, `funcOpNorm_eq_norm_momentVector`, `funcOpNorm_eq_l2Norm_rieszRep`, `rieszRep_integralFunctional_eq_one` (Lemma 29), `exists_real_orthonormal_basis`, `isRealPreserving_iff_rieszRep_im_eq_zero` (Appendix B.2), `exists_conjClosure_orthonormal_basis`, `exists_conjClosure_orthonormal_basis_eq`.
- **Admissibility & Mixture Sampling** ([`Admissibility.lean`](Papers/arxiv_2609_09506/Admissibility.lean)): `isRelAdmissible_iff_smallBall`, `relTailProb_necessary_null`, `isRelAdmissible_of_memLp_inv`, `isAbsAdmissible_of_memLp`, `hasRefWeightConcentration_iff_exists_exp_integral_le_two`, `mixed_sampling_relative_admissibility` (Appendix B.3).
- **Least-Squares Construction & Asymptotics** ([`LeastSquares.lean`](Papers/arxiv_2609_09506/LeastSquares.lean)): `isExactOnV_lsWeights`, `lsApprox_minimizer`, `real_lsWeights_of_isRealPreserving` (Appendix B.4), `integral_refQuadEval_pi`, `integral_empGramian_pi`, `empGramian_tendsto_one_ae`, `lsWeights_tendsto_refWeight_ae` (Lemma 10).
- **Gramian Concentration & Weight Approximation** ([`Concentration.lean`](Papers/arxiv_2609_09506/Concentration.lean)): `gramian_concentration` (Appendix B.5), `inv_gramian_concentration` (Lemma 11), `deterministic_weight_perturbation` (Lemma 12), `deterministic_good_node_bounds` (Corollary 13), `admissible_M_window` (Lemma 14), `finite_sample_weight_approx` (unified over `ApproxVariant.rel` and `ApproxVariant.abs`).
- **Positive, Stable & Constructive Tchakaloff Rules** ([`Stability.lean`](Papers/arxiv_2609_09506/Stability.lean)): `positive_intermediate_rule` (Theorem 6, Corollary 15), `ref_weight_empirical_concentration` (Lemma 18), `stable_intermediate_rule`, `stable_intermediate_approximation` (Corollary 19), `constructive_l2_tchakaloff` (Theorem 7), `l2_tchakaloff_conjugate_of_basis`, `l2_tchakaloff_conjugate` (Theorem 8), plus joint witnesses `witness_real_shifted_legendre_on_unit_interval` and `witness_complex_non_conjClosed_unit_interval`.
- **Carathéodory–Steinitz Pruning Variants** ([`Pruning.lean`](Papers/arxiv_2609_09506/Pruning.lean)): `positive_caratheodory_pruning` (Appendix B.6), `positive_pruned_quadCondNum_one`, `algebraic_pruning` (Corollary 21), `complex_nonnegative_pruning` (Corollary 22), `conjugate_symmetry_pruning`.
- **Subspace Admissibility Criteria & Separation** ([`Subspaces.lean`](Papers/arxiv_2609_09506/Subspaces.lean)): `relTailProb_eq_zero_of_finite_K_pos_Linf` (Lemma 24), repaired `isRelAdmissible_of_finite_K_isolated_zero` and `isRelAdmissible_of_finite_K_isolated_zeros` (Lemma 26), `isRelAdmissible_induced_of_christoffel_tail` (Lemma 28), `isRelAdmissible_induced_of_singularity` (`ex:singularity`), `isRelAdmissible_induced_of_freud` (`ex:freud`), and separation theorem `exists_relAdmissible_absAdmissible_not_hasRefWeightConcentration`.
- **Source Discrepancy Counterexamples & Repairs** ([`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean)): `counterexample_finite_K_isolated_zero`, `isoZero_fails_exterior_lower_bound`, `counterexample_quant_sample_complexity`, `quant_sample_complexity_of_le`, `quant_sample_complexity_unconditional`.

## Formalization Notes

This document records two minor source statement discrepancies identified while formalizing Filip Bělík, Akil Narayan, and John Turnage, *"Constructive Tchakaloff results and well-conditioned quadrature through randomized least squares"* (`arXiv:2609.09506`), together with formalized counterexamples on genuine carriers and sharp repaired theorems verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in [`Papers/arxiv_2609_09506/Errata.lean`](Papers/arxiv_2609_09506/Errata.lean) and [`Papers/arxiv_2609_09506/Subspaces.lean`](Papers/arxiv_2609_09506/Subspaces.lean).

---

### 1. Exterior Lower-Bound Omission in Lemma 26 (Appendix A.2)

- **Source location**: Lemma 26 (Appendix A.2, `subspaces.tex:125-184`, `arXiv:2609.09506`).
- **Discrepancy**: The formal statement of Lemma 26 (`subspaces.tex:125-140`) assumes $K < \infty$, $Q < \infty$, $D \subset \mathbb{R}^d$, a local algebraic lower bound $|L(\mathbf{x})| / \|\mathcal{L}\|_{V^*} \ge C \|\mathbf{x} - \mathbf{c}\|_2^\alpha$ ($C > 0$, $0 < \alpha < d/2$) near an isolated zero $\mathbf{c} \in \mathrm{int}(D)$, and bounded Lebesgue density of $\rho$ near $\mathbf{c}$. However, the proof (`subspaces.tex:152-153`) explicitly invokes an unstated hypothesis: *"Since $L$ is bounded away from zero outside a neighborhood of $\mathbf{c}$, the set $E_J$ lies in that neighborhood for all sufficiently large $J$."* Without a uniform positive lower bound on $|L(\mathbf{x})|$ outside a neighborhood of $\mathbf{c}$ in $D$, $L$ can vanish identically on a positive-measure component of $D$ away from $\mathbf{c}$, violating the necessary condition $\rho(\{x \in D : L(x) = 0,\, k(x) > 0\}) = 0$.
- **Formalized counterexample (`Papers.arxiv_2609_09506.counterexample_finite_K_isolated_zero`, [`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean))**:
  Working on `EuclideanSpace ℝ (Fin 1)` ($d = 1$) with $D = [-1, 1] \cup [2, 3]$, $\mu = \frac{1}{3}\,\mathrm{vol}|_D$ (a probability measure), $\tau^2 \equiv 1$ ($\rho = \mu$), $N = 2$ with $L^2_\mu$-orthonormal basis
  $$\varphi_0(x) = \frac{3}{2}|x|^{1/4}\mathbf{1}_{[-1,1]}(x), \qquad \varphi_1(x) = \sqrt{3}\,\mathbf{1}_{[2,3]}(x),$$
  and $\mathcal{L}(v) = \int \overline{\varphi_0}\,v\,d\mu$ (so $L = \varphi_0$, $\|\mathcal{L}\|_{V^*} = 1$), all literal hypotheses of Lemma 26 hold at $\mathbf{c} = 0 \in \mathrm{int}(D)$ with $\alpha = 1/4 < 1/2$, $K \le 6 < \infty$, $Q \le 6 < \infty$, and Lebesgue density $1/3$ everywhere, yet $\neg\,\mathrm{IsRelAdmissible}\,\mu\,\varphi\,\mathcal{L}\,\tau^2$ because $L = 0$ and $k = 3 > 0$ on $[2, 3]$ with $\rho([2, 3]) = 1/3 > 0$. `Papers.arxiv_2609_09506.isoZero_fails_exterior_lower_bound` confirms that the missing exterior lower-bound hypothesis fails on this instance.
- **Sharp repair**:
  - Single isolated zero: `Papers.arxiv_2609_09506.isRelAdmissible_of_finite_K_isolated_zero` ([`Subspaces.lean`](Papers/arxiv_2609_09506/Subspaces.lean)), adding `∃ L_ext > 0, ∀ x ∈ D \ Metric.ball c r₀, L_ext * funcOpNorm μ φ Lfn ≤ ‖rieszRep φ Lfn x‖` (matching `subspaces.tex:152`).
  - Finite isolated zeros (Remark 27, `subspaces.tex:188-199`): `Papers.arxiv_2609_09506.isRelAdmissible_of_finite_K_isolated_zeros` ([`Subspaces.lean`](Papers/arxiv_2609_09506/Subspaces.lean)), adding the analogous uniform lower bound outside $\bigcup_{i=1}^R B(c_i, r_i)$.

---

### 2. Large-$\sigma$ Asymptotic Behavior in the Quantitative Sample Complexity Lemma (Appendix B.1)

- **Source location**: Quantitative Sample Complexity Lemma (Section 2, `preliminaries.tex:684-706`, and Appendix B.1, `lemmas.tex:4-67`, `arXiv:2609.09506`).
- **Discrepancy**: For $r > 2$ and $C_r \coloneqq \|(\cos\gamma)^{-1}\|_{L^r_\rho}^r < \infty$, the Quantitative Sample Complexity Lemma states unconditionally (for fixed $\mu,\rho,V,\mathcal{L},r,\xi$ and all $\sigma > 0$ as in the finite-sample weight approximation theorem) that the sample size $M$ in the $\star = \mathrm{rel}$ case may be chosen satisfying
  $$M = O\!\left(\left(\frac{C_r}{\xi}\right)^{2/(r-2)} \left(\frac{Q}{\sigma^2}\log\!\left(\frac{4N}{\xi}\right)\right)^{r/(r-2)}\right).$$
  As $\sigma \to \infty$, the right-hand side vanishes at rate $\sigma^{-2r/(r-2)} \to 0$, whereas every sample count $M \in \mathbb{N}$ with $M \ge 1$ (and in fact $M \ge \frac{6QJ}{\sigma^2}\log\frac{4N}{\xi} \ge \frac{6Q}{c_0^2}\log\frac{4N}{\xi}$ from the threshold $J \ge \sigma^2 / c_0^2$ in `ls-positive-weights.tex:494`) is bounded away from zero. In `lemmas.tex:30-46`, $J = (14 A C_r / \zeta)^{2/(r-2)}$ can also fail the constraint $J \ge \sigma^2 / c_0^2$ when $\sigma$ is large.
- **Formalized counterexample (`Papers.arxiv_2609_09506.counterexample_quant_sample_complexity`, [`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean))**:
  On $D = \mathbb{R}$ with $\mu = \mathrm{vol}|_{[0,1]}$, $N = 1$, $\varphi_0 \equiv 1$, $\mathcal{L}(v) = \int v\,d\mu$, $\tau^2 \equiv 1$, $r = 4 > 2$, and $\xi = 1/2$, we verify $Q = 1$, $\cos\gamma \equiv 1$, $C_4 = 1 < \infty$, and relative admissibility, and prove that no uniform constant $C > 0$ satisfies the stated upper bound for all $\sigma > 0$.
- **Sharp repairs ([`Errata.lean`](Papers/arxiv_2609_09506/Errata.lean))**:
  1. **Bounded-$\sigma$ regime (`0 < σ ≤ σ₀`)**: `Papers.arxiv_2609_09506.quant_sample_complexity_of_le` proves relative admissibility and the exact paper scaling $M \le C_{r,\sigma_0} (C_r / \xi)^{2/(r-2)} ((Q / \sigma^2)\log(4N/\xi))^{r/(r-2)}$ with an explicit constant `quantComplexityConstLe r σ₀` for all $\sigma \in (0, \sigma_0]$.
  2. **Unconditional all-$\sigma$ regime (`∀ σ > 0`)**: `Papers.arxiv_2609_09506.quant_sample_complexity_unconditional` (and `quant_sample_complexity_unconditional_exists`) proves relative admissibility and the sharp `max`-floor bound
     $$M \le C_r^{\mathrm{uncond}} \max\!\left\{\left(\frac{C_r}{\xi}\right)^{2/(r-2)} \left(\frac{Q}{\sigma^2}\log\!\left(\frac{4N}{\xi}\right)\right)^{r/(r-2)},\; Q\log\!\left(\frac{4N}{\xi}\right)\right\}$$
     with explicit constant `quantComplexityConst r` depending only on $r > 2$.
