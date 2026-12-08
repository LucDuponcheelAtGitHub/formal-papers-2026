# Formalization of `arXiv:2609.10793v1`: Henstock--Kurzweil Gauge Integral in the Non--Gaussian Regime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yuri N. Berdinsky, *"Henstock--Kurzweil Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction"* (`arXiv:2609.10793v1`), placed strictly inside `namespace Papers.arxiv_2609_10793`. All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses.

## Source & Attribution

- **Title**: *Henstock--Kurzweil Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction*
- **Author(s)**: Yuri N. Berdinsky
- **Copyright**: Copyright © 2026 Yuri N. Berdinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.10793 (`arXiv:2609.10793v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Coverage

All formalizable definitions, propositions, theorems, and explicit analytic formulas in the compiled TeX source (`HkNonGaussian_en.tex`, `arXiv:2609.10793v1`) are proved in Lean 4 under standard Lean axioms:

- **Section 2 (`CylindricalGauge.lean`)**:
  - Cylindrical intervals `I = {φ ∈ H : P φ ∈ J}` (`CylindricalInterval`), gauges `δ : H → (0, ∞)` (`Gauge`), Henstock tagged cylindrical partitions (`TaggedCylindricalPartition`), Euclidean `δ`-fineness (`TaggedCylindricalPartition.IsDeltaFine`), and Cousin's lemma (`exists_isDeltaFine_taggedCylindricalPartition`, `exists_isDeltaFine_euclidean`).
  - Box and improper full-space Henstock--Kurzweil gauge integrals (`HasBoxHKIntegral`, `HasImproperHKIntegral`), exact `ε`-`δ` equivalence over cylindrical Riemann sums (`hasBoxHKIntegral_iff_cylindrical`), and compatibility with Lebesgue/Bochner integration (`hasBoxHKIntegral_of_integrableOn`, `hasBoxHKIntegral_iff_integrableOn_of_nonneg` via `PaperLib.Analysis.BoxIntegral.Hierarchy`, and `hasImproperHKIntegral_of_integrable` for Remark 2.4).
  - Fundamental finite-dimensional Gaussian gauge integral (`integral_exp_neg_gaussianQuadraticAction`, `hasImproperHKIntegral_gaussianQuadraticAction` for Theorem 2.5), free-field two-point correlation function (`integral_mul_exp_neg_gaussianQuadraticAction`, `hasImproperHKIntegral_mul_gaussianQuadraticAction`), and a non-diagonal `2 × 2` positive-definite and rank-1 cylindrical witness (`exists_nondegenerate_cylindricalGauge_witness`).
- **Section 3 (`OneMode.lean` & `InfluenceFunctional.lean`)**:
  - One-mode Boltzmann weight `oneModeWeight`, integral `nonGaussianOneModeIntegral`, and polynomial moments `oneModeMoment`, together with improper HK gauge identifications (`hasImproperHKIntegral_oneModeWeight`, `hasImproperHKIntegral_pow_mul_oneModeWeight`).
  - Absolute integrability of all polynomial moments (Theorem 3.1: `integrable_pow_mul_oneModeWeight`, `integrable_abs_pow_mul_oneModeWeight`, `nonGaussianOneModeFinite`).
  - Strict positivity, strict coupling monotonicity, and closed-form Gaussian evaluation at `λ = 0` (Proposition 3.2: `nonGaussianOneModePos`, `nonGaussianOneModeStrictAntiOn`, `nonGaussianOneModeAntitone`, `nonGaussianOneModeFreeValue`).
  - Differentiation under the integral sign on `(0, ∞)`, `C^∞` smoothness, explicit `k`-th coupling derivatives `(-1)^k M_{4k}(ω, j, λ)`, one-sided right derivatives at `λ = 0`, and `C^∞` regularity on `[0, ∞)` (Theorem 3.3: `hasDerivAt_oneModeMoment`, `iteratedDeriv_nonGaussianOneModeIntegral`, `nonGaussianOneModeSmooth`, `hasDerivWithinAt_oneModeIntegral_zero`, `nonGaussianOneModeDifferentiable`, `nonGaussianOneModeDerivAtZero`, `contDiffOn_Ici_oneModeMoment`).
  - Free Gaussian even-moment formulas and Example 3.5 quantitative first-order partition-function bounds (`oneModeMoment_even_free`, `nonGaussianOneMode_partition_firstOrder_bounds`).
- **Section 4 (`InfluenceFunctional.lean`)**:
  - `M`-mode non-Gaussian influence functional `nonGaussianInfluenceFunctional`, diagonal-matrix quadratic action equivalence (`nonGaussianInfluenceFunctional_eq_integral_matrix`), and improper HK gauge identification (`hasImproperHKIntegral_nonGaussianInfluenceFunctional`).
  - Exact factorisation into one-mode integrals (Theorem 4.1: `nonGaussianInfluenceFactorises`, `nonGaussianInfluenceFactorises_matrix`).
  - Positivity, Gaussian upper bound, free-field matrix determinant formula `(2π)^{M/2} (det A)^{-1/2} exp((1/2) j^T A⁻¹ j)`, `C^∞` smoothness on `(0, ∞)` and `[0, ∞)`, and explicit absolutely-convergent integral formulas for every `k`-th coupling derivative (Theorem 4.2: `nonGaussianInfluenceBounded`, `nonGaussianInfluenceFreeValue`, `nonGaussianInfluenceFreeValue_matrix`, `contDiffOn_Ioi_nonGaussianInfluenceFunctional`, `contDiffOn_Ici_nonGaussianInfluenceFunctional`, `iteratedDeriv_nonGaussianInfluenceFunctional`, `iteratedDerivWithin_Ici_nonGaussianInfluenceFunctional`).
- **Section 5 (`ChernoffSplitting.lean`)**:
  - Banach-algebra exponential remainder estimates, uniform-on-compacts and pointwise bounded Chernoff product theorem (`chernoff_theorem_bounded_uniformOn`, `chernoff_theorem_bounded`), and Banach-algebra Lie--Trotter formula (`lieTrotter_banachAlgebra`, building on `TauCeti.Analysis.Normed.Algebra.Exponential`).
  - One-step splitting operator `chernoffOneStep`, strong Chernoff families (`IsStrongChernoffFamily`), and strong-operator-topology Chernoff and Lie--Trotter splitting on arbitrary complex Hilbert spaces (Theorem 5.2: `strong_chernoff_bounded`, `strong_lieTrotter`, `nonGaussianChernoffSplitting`, `nonGaussianChernoffSplitting_oneStep`).
  - Second-order Baker--Campbell--Hausdorff commutator defect (`isBigO_chernoffOneStep_sub_exp_sub_commutator`, `isBigO_chernoffOneStep_sub_exp_sq`, `commutator_eq_zero_of_chernoffOneStep_eq_exp`) and a non-commuting two-level Pauli operator witness (`exists_noncommuting_chernoffSplitting_witness`).
- **Section 6 (`InfluenceFunctional.lean`)**:
  - Although Section 6 notes that the four illustrative physical models are heuristic applications rather than formal stochastic PDEs or neural/financial processes in the original paper, the explicit mathematical integral and derivative identities used in Sections 6.1–6.4 (Duffing stationary weight and variance derivatives `duffing_rescaled_variance_deriv_zero`, `duffing_physical_variance_deriv_zero`, logarithmic influence derivative `hasDerivWithinAt_log_nonGaussianInfluenceFunctional_zero`, and Wilson--Cowan `λ = 1/3` specialization `wilsonCowan_influence_eq`, `wilsonCowan_influence_bounds`) are verified in `InfluenceFunctional.lean`. Informal motivating commentary on continuum Kuelbs--Steadman spaces, $\zeta$-regularized determinants, and unbounded Trotter--Kato semigroups (Remarks 2.6, 5.3, and Section 8 outlook) is heuristic background accompanying the finite-mode and bounded-generator theorems.

## Formalization Notes

All numbered theorems, propositions, and examples in Sections 2.3, 3, 4, and 5 of `HkNonGaussian_en.tex` (`arXiv:2609.10793v1`) hold as stated. The two notes below record minor precision clarifications in the prose definitions and illustrative application formulas of `arXiv:2609.10793v1`, together with compiling Lean counterexamples and verified formulations:

1. **Section 2.2, Definition 2.2 & Cousin's Lemma (`HkNonGaussian_en.tex:327-358`, `arXiv:2609.10793v1`)**:
   - *Source statement*: Definition 2.1 defines cylindrical intervals using half-open base boxes $J = \prod_{r=1}^k (a_r, b_r] \subset \mathbb{R}^k$. Definition 2.2 defines a tagged partition as a finite collection $\{(\varphi_j, I_j)\}_{j \le N}$ with tags $\varphi_j \in I_j$ (so $P_j \varphi_j \in J_j$), and states on lines 355–356 that Cousin's lemma guarantees $\delta$-fine partitions exist for every gauge $\delta : \mathcal{H} \to (0, \infty)$.
   - *Precision note*: Under strict half-open membership $\varphi_j \in I_j$ (excluding the left boundary of $(a_r, b_r]$), Cousin's lemma does not hold in general because a gauge can shrink faster than the distance to the omitted left endpoint. On $I_0 = (0, 1] \subset \mathbb{R}$ with the gauge $\delta(x) = x/2$ for $x > 0$ and $\delta(x) = 1$ for $x \le 0$, any finite partition into half-open subintervals $(a_j, b_j]$ has a cell $(0, b_{j_0}]$ with $a_{j_0} = 0$; any tag $t \in (0, b_{j_0}]$ satisfies $t > 0$ and $y = t/4 \in (0, b_{j_0}]$, yet $|y - t| = \frac{3}{4}t > \frac{1}{2}t = \delta(t)$.
   - *Verified counterexample and formulation*: Proved in `Papers.arxiv_2609_10793.strictHalfOpenTag_cousin_counterexample` (`Papers/arxiv-2609.10793/InfluenceFunctional.lean`). Following standard Henstock--Kurzweil conventions and `Mathlib.Analysis.BoxIntegral.Partition.Tagged` (`TaggedPrepartition.IsHenstock`), `Papers.arxiv_2609_10793.TaggedCylindricalPartition.tag_mem_closedBase` (`Papers/arxiv-2609.10793/CylindricalGauge.lean`) requires $P\varphi_j \in \overline{J_j}$ (`BoxIntegral.Box.Icc J`), under which Cousin's lemma holds unconditionally (`Papers.arxiv_2609_10793.exists_isDeltaFine_taggedCylindricalPartition`, `Papers.arxiv_2609_10793.exists_isDeltaFine_euclidean`).

2. **Section 6.1, Duffing Oscillator Variance Derivative (`HkNonGaussian_en.tex:767-791`, `arXiv:2609.10793v1`)**:
   - *Source statement*: After setting $\omega = 1/T$ and rescaling $\lambda \to \lambda/T$ (line 767), line 771 defines $\langle x^2 \rangle_\lambda = M_2(\omega, 0, \lambda)/M_0(\omega, 0, \lambda)$ and evaluates $\partial_\lambda \langle x^2 \rangle|_0 = -12 T^3$. Lines 783–790 then write the stationary partition function using the unrescaled Duffing coupling as $I(1/T, 0, \lambda/T)$ while repeating $\partial_\lambda \langle x^2 \rangle_\lambda|_0 = -12 T^3$.
   - *Precision note*: The value $-12 T^3$ is the derivative with respect to the rescaled coupling $\tilde{\lambda} = \lambda/T$. When differentiated with respect to the unrescaled physical coupling $\lambda$ appearing in $I(1/T, 0, \lambda/T)$, the chain rule introduces an extra factor of $1/T$, yielding $\partial_\lambda \big(M_2(1/T, 0, \lambda/T)/M_0(1/T, 0, \lambda/T)\big)\big|_0 = -12 T^2$, which differs from $-12 T^3$ whenever $T \neq 1$ (for instance, at $T = 2$ one obtains $-48 \neq -96$).
   - *Verified counterexample and formulation*: Both derivatives and the $T = 2$ counterexample are proved in `Papers/arxiv-2609.10793/InfluenceFunctional.lean`: `Papers.arxiv_2609_10793.duffing_rescaled_variance_deriv_zero` (`-12 * T ^ 3`), `Papers.arxiv_2609_10793.duffing_physical_variance_deriv_zero` (`-12 * T ^ 2`), and `Papers.arxiv_2609_10793.duffing_unrescaled_variance_deriv_counterexample`.

## Module Map

| File | Description |
| :--- | :--- |
| `Papers/arxiv-2609.10793.lean` | Public umbrella exporting all four modules |
| `Papers/arxiv-2609.10793/CylindricalGauge.lean` | Section 2: cylindrical intervals, gauges, Cousin's lemma, Lebesgue compatibility, Gaussian integral & two-point function |
| `Papers/arxiv-2609.10793/OneMode.lean` | Section 3: one-mode non-Gaussian weight, moments, finiteness, positivity, monotonicity, `C^∞` coupling smoothness & Example 3.5 |
| `Papers/arxiv-2609.10793/InfluenceFunctional.lean` | Section 4 & Section 6: HK identifications, factorisation, matrix determinant bounds, higher quartic-moment derivatives, explicit application identities & counterexamples |
| `Papers/arxiv-2609.10793/ChernoffSplitting.lean` | Section 5: Banach-algebra exponential bounds, strong Chernoff/Lie--Trotter splitting, commutator asymptotics & two-level witness |
| `Papers/arxiv-2609.10793/formalization.yaml` | `mathlib-initiative/formalization.yaml` `v0.4` provenance, license, axiom, and fidelity manifest |

## Related formalizations

- **Companion Lean formalization (Yuri N. Berdinsky)** ([https://doi.org/10.5281/zenodo.21364715](https://doi.org/10.5281/zenodo.21364715)) — Original Lean formalization referenced in arXiv:2609.10793; this Lean 4 package is an independent AI-generated formalization from the paper.
