# Predictive Holonomy and Minimal Completion of Coarse Dynamics (`arXiv:2610.13951v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of *Predictive Holonomy and Minimal Completion of
Coarse Dynamics* (`arXiv:2610.13951v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero external megatheorem axioms and zero unproven
conjecture hypotheses. All paper-specific definitions, structures, lemmas, and theorems live inside
`namespace Papers.arxiv_2610_13951` and are exported through `Papers/arxiv_2610_13951.lean`.

## Formalization Notes

All main theorems, propositions, lemmas, and corollaries of *Predictive Holonomy and Minimal
Completion of Coarse Dynamics* (`arXiv:2610.13951v1`) hold as stated under standard Lean axioms. We
record one intermediate arithmetic display discrepancy in Appendix C that does not affect the
stated headline asymptotic formula.

### 1. Intermediate Squared Fisher Norm Display in Appendix C (`arXiv:2610.13951v1`, `main.tex` lines 1076–1085)

- **Source location**: `main.tex` (`arXiv:2610.13951v1`),
  Appendix C ("Exact rational data for the depth-two example"), lines 1070–1086.
- **Displayed step vs. exact rational value**: For the depth-two five-state Markov chain at macrostate $q = (3/5, 2/5)^{\mathsf T}$, Appendix C correctly computes
  $M_2 q = \frac{1}{3125}(1, -1)^{\mathsf T}$ (line 1072), and then displays the intermediate
  squared Fisher norm as
  $$\|M_2 q\|_{F(q)}^2 = \frac{1}{3\,750\,000}$$
  (line 1078) followed by
  $$\frac{1}{2(4!)^2}\,\frac{1}{3\,750\,000} = \frac{1}{2\,700\,000\,000}$$
  (lines 1082–1084). Evaluating $\|v\|_{F(q)}^2 = \sum_i v_i^2 / q_i$ directly gives
  $$\|M_2 q\|_{F(q)}^2 = \frac{1}{3125^2}\left(\frac{5}{3} + \frac{5}{2}\right)
    = \frac{1}{9\,765\,625} \cdot \frac{25}{6} = \frac{1}{2\,343\,750}.$$
  Multiplying the true squared Fisher norm $\frac{1}{2\,343\,750}$ by
  $\frac{1}{2(4!)^2} = \frac{1}{1152}$ yields
  $$\frac{1}{1152} \cdot \frac{1}{2\,343\,750} = \frac{1}{2\,700\,000\,000}$$
  (whereas $\frac{1}{1152} \cdot \frac{1}{3\,750\,000} = \frac{1}{4\,320\,000\,000}$), so the
  headline short-time Kullback–Leibler predictive holonomy coefficient $\frac{1}{2\,700\,000\,000}$
  in Eq. `\eqref{eq:t8}` (`main.tex` lines 801 and 1084, and Appendix D line 1107) is exact.
- **Lean verification**: In `Papers/arxiv_2610_13951/CompletionLadder.lean`,
  `Papers.arxiv_2610_13951.depthTwoChain_fisherNormSq` proves the exact rational identity
  `fisherNormSq (![3 / 5, 2 / 5]) (depthTwoChain.memoryMoment 2 *ᵥ ![3 / 5, 2 / 5]) = 1 / 2343750`,
  `Papers.arxiv_2610_13951.depthTwoChain_fisherNormSq_ne_appendix_display` verifies both
  inequalities against `1 / 3750000` alongside `(1 / (2 * (4!)^2)) * (1 / 2343750) = 1 / 2700000000`,
  and `Papers.arxiv_2610_13951.depthTwoChain_klDiv_isBigO` establishes the stated
  `(1 / 2700000000) * t ^ 8 + O(t ^ 9)` asymptotic law.

## Source & Attribution

- **Title**: *Predictive Holonomy and Minimal Completion of Coarse Dynamics*
- **Author(s)**: Maxim V. Churilov
- **Copyright**: Copyright © 2026 Maxim V. Churilov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.13951 (`arXiv:2610.13951v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Overview

The formalization covers all compiled mathematical sections of `arXiv:2610.13951v1` (`main.tex`
Sections 2–11 and Appendices A–C, together with the three `\input` supplements
`additional_results.tex`, `frontier_results.tex`, and `final_results.tex`; the numerical test-suite
summary in Appendix D is reflected algebraically by the exact symbolic ladder and perturbation
certificates):

- `OperationalState.lean` (Sections 2 & 10): discrete-time controlled stochastic processes,
  admissible histories, counterfactual predictive equivalence,
  the canonical predictive state quotient, the predictive state
  completion principle (Section 10), predictive holonomy on probability
  measures and stochastic matrices, and a concrete non-memoryless witness on `Bool`.
- `CoarseDynamics.lean` (Sections 3–4 & Appendix B): stochastic coarse-graining `C * R = 1`,
  effective Markov generator `K = C * L * R` (Section 3.1 Proposition), exact semigroup defect
  factorization `T_{s+t} - T_s T_t = C e^{sL} Q e^{tL} R`, Mori–Zwanzig
  Volterra equation and Laplace resolvent identity, recursive memory-jet tomography, Appendix B
  mixed-derivative defect identities, and the baseline `depthZeroChain`.
- `HankelRank.lean` (Sections 5.1, 5.3 & 8): finite and infinite block memory-Hankel operators,
  linear closure rank `r_cl`, controllable/observable/hidden-subspace
  rank bounds, and memory depth `d_⋆`.
- `MinimalCompletion.lean` (Section 5.2 & Appendix A): exact linear auxiliary completions, lower
  bound `r_cl ≤ dim(z)` for arbitrary completions, construction of a controllable and observable
  completion of dimension `r_cl`, characterization of minimality by joint controllability and
  observability, and similarity uniqueness.
- `HoKalman.lean` (Section 5.2 & Appendix A): finite stabilization at `p, q ≤ r_cl` and Ho–Kalman Moore–Penrose pseudoinverse realization.
- `PositiveRealization.lean` (Sections 5.2, 9 & 11.1): four-way Markovian closure dichotomy, strong lumpability `C * L = K' * C` implying `r_cl = 0`, and positive
  Markov completion dimension `r_cl ≤ r_+`.
- `InformationGeometry.lean` (Section 6): squared Fisher tangent norm `fisherNormSq`, local
  `f`-divergence Hessian expansion, and the
  `t^{2 d_⋆ + 4}` short-time curvature-depth scaling law for `InformationTheory.fDiv` and
  `InformationTheory.klDiv`.
- `CompletionLadder.lean` (Section 7 & Appendix C): exact rational Markov chains at `(d_⋆, r_cl) =
  (0, 1)`, `(1, 2)`, and `(2, 3)` with short-time Kullback–Leibler predictive holonomy expansions
  `(3 / 256) t^4 + O(t^5)`, `(1 / 6048) t^6 + O(t^7)`, and `(1 / 2700000000) t^8 + O(t^9)`.
- `RobustCertificates.lean` (`additional_results.tex`, `frontier_results.tex`,
  `final_results.tex`): Weyl singular-value perturbation rank certification, entrywise bounded/sub-Gaussian sampling certificates, and structured rectangular Matrix-Bernstein closure
  certificates, using the general Girko-hermitized
  rectangular Matrix Bernstein inequality in
  `PaperLib/Probability/Concentration/MatrixBernstein/Rectangular.lean`.

## Formalization Conventions

- **0-indexed singular values**: `Matrix.singularValue` is 0-indexed in Lean, so the `k`-th and
  `r`-th singular values $\sigma_k$ and $\sigma_r$ of the source are written
  `H.singularValue (k - 1)` and `H.singularValue (r - 1)` with explicit `1 ≤ k` and `0 < r` guards
  to avoid `0 - 1 = 0` natural-number truncation.
- **Confidence and sample-count parameters**: High-probability concentration bounds carry explicit
  `0 < N`, `0 < δ`, and `δ ≤ 1` hypotheses ensuring well-posed empirical averages `(1 / N) • ∑ s, Z s`
  and non-trivial probability bounds `1 - δ` inside `Real.log ((d₁ + d₂) / δ)`.
- **Local `f`-divergence regularity**: Section 6 makes the standing smooth-divergence and curve
  regularity explicit via `ContDiffAt ℝ 3 f 1` (`f 1 = 0`, `0 < deriv^[2] f 1`) and `r(t) - q =
  O(t)` at an interior reference distribution `q` (`∀ i, 0 < q i`).

## Statement & Calculation Notes

See `## Formalization Notes` for a note on the intermediate squared Fisher norm display in Appendix C (`1 /
2,343,750` vs. `1 / 3,750,000`), which leaves the headline `t^8` coefficient `1 / 2,700,000,000`
in `\label{eq:t8}` unchanged.
