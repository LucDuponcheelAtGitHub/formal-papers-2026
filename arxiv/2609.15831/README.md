# Formalization of `arXiv:2609.15831`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Superconvergence of Centered Finite Difference Approximations** by
Mario J. Bencomo, Joseph Igot, and Emma Maltes.

## Formalization Notes

The notes below record two mathematical discrepancies identified in proof steps of the compiled source
`main.tex` (`arXiv:2609.15831`, staged LaTeX source dated February
7, 2026; arXiv publication date `2026-09-14` per `SOURCE_LICENSE.txt`),
together with formal Lean counterexamples and amended statements proved in `Papers/arxiv_2609_15831/`.

---

### 1. Zeroth-Moment Factor and Reduced Linear System for Even Derivatives on Odd-Centered Stencils

- **Source location**: `main.tex`, Section 2.2, Proof of
  Theorem , Equations , , and
  , lines 650–673 (`arXiv:2609.15831`, staged source dated February 7, 2026).
- **Note**:
  1. For an odd-centered stencil with $N = 2M + 1$, $a_0 = 0$, $a_{-n} = -a_n$, and symmetric
     coefficients $\tilde c_{-n} = \tilde c_n$, Equation  (line 650) writes
     $[A\mathbf c]_i = 2\sum_{n=0}^M \tilde c_n a_n^{i-1}$ for odd $i$. While $a_0^{i-1} = 0$ for
     odd $i \ge 3$, at $i = 1$ ($i - 1 = 0$, where $a_0^0 = 0^0 = 1$) the literal matrix-vector
     product from  is
     $$[A\mathbf c]_1 = \tilde c_0 + 2 \sum_{n=1}^M \tilde c_n,$$
     whereas  evaluates at $i = 1$ to $2\tilde c_0 + 2 \sum_{n=1}^M \tilde c_n$,
     differing by $\tilde c_0$ whenever $\tilde c_0 \neq 0$.
  2. In  and  (lines 656–673), the $(M+1) \times (M+1)$
     matrix $\hat A$ is printed with only $M$ columns ($a_1, \dots, a_M$), omitting the first column
     $[1, 0, \dots, 0]^T$ corresponding to $a_0 = 0$. Moreover, even with $[1, 0, \dots, 0]^T$
     restored as the first column, solving $\hat A \hat{\mathbf c} = \frac{1}{2}\mathbf e_{\ell+1}$
     against row $[1, 1, \dots, 1]$ enforces $\tilde c_0 + \sum_{n=1}^M \tilde c_n = 0$ (for
     $\ell \ge 1$) instead of the true zeroth-moment equation
     $\frac{1}{2}\tilde c_0 + \sum_{n=1}^M \tilde c_n = 0$. Finally, because $a_0 = 0$, the node
     tuple $[a_0, a_1, \dots, a_M]$ does not satisfy the positivity hypothesis $0 < x_1 < \cdots$
     of Lemma  cited on line 673.
  *(Minor typographical note: on line 573 in the proof of ,
  $\hat A \hat{\mathbf c} = \mathbf e_{\ell+1}$ and $\hat{\mathbf c}^T \mathbf r_* = d_{\ell+1}$
  omit the factor $\frac{1}{2}$ from , whereas the true relation is
  $2\hat{\mathbf c}^T \mathbf r_* = d_{\ell+1}$, leaving $K_1 \neq 0 \iff d_{\ell+1} \neq 0$
  unchanged.)*
- **Formal counterexamples**:
  - `CenteredFD.erratum_evenDeriv_oddStencil_eq_Ac2_counterexample` and
    `CenteredFD.erratum_evenDeriv_oddStencil_hatA_counterexample`
    (`Papers/arxiv_2609_15831/Examples.lean`), instantiated on the 3-point centered stencil `C3`
    (`a = ![-1, 0, 1]`, $M = 1$, $\ell = 1$, $k = 2$), which satisfies every hypothesis of
     ($1 \le \ell$, $2 < 3$, strictly increasing, centered) and has canonical
    weights $\tilde{\mathbf c} = [1/2, -1, 1/2]$ ($\tilde c_0 = -1 \neq 0$). At row $i = 1$
    ($m = 0$), $[A\mathbf c]_1 = 0$ while $2\sum_{n=0}^1 \tilde c_n a_n^0 = -1 \neq 0$; and with the
    `a_0 = 0` column included, $\hat A [\tilde c_0, \tilde c_1]^T \neq \frac{1}{2}\mathbf e_2$, the
    solution $[-1/2, 1/2]^T$ to $\hat A \mathbf w = \frac{1}{2}\mathbf e_2$ fails the full
    Vandermonde equation at row $0$, and `hatPos 0 = 0` is not positive.
- **Amended statements**:
  - `CenteredFD.sum_odd_symm_mul_pow_zero` and `CenteredFD.sum_odd_symm_mul_pow_even_pos`
    (`Papers/arxiv_2609_15831/CenteredStencil.lean`) state the exact zeroth- and positive-even-moment
    identities separately.
  - `CenteredFD.reducedEvenSystem_fdWeights` (`Papers/arxiv_2609_15831/Superconvergence.lean`)
    reduces the positive-index equations for $1 \le \ell$ to the invertible $M \times M$ generalized
    Vandermonde system `[a_n^{2(i+1)}]` on the strictly positive nodes $0 < a_1 < \cdots < a_M$, to
    which Lemma  (`CenteredFD.det_genVandermonde_ne_zero`) applies directly,
    fixing $\tilde c_0$ uniquely from row $0$ afterward.

---

### 2. Open-Interval Maxima $\max_{x \in (a, b)} |f^{(m)}(x)|$ in Lagrange Remainder Bounds

- **Source location**: `main.tex`, Section 2.1 line 371
  (proof of Theorem ), Section 2.2 line 551 (proof of Theorem
  ), and Section 2.3 line 768 (proof of the Matching-Parity Theorem).
- **Note**: In each proof, $f : (a, b) \to \mathbb{R}$ is assumed only to be sufficiently
  differentiable on the open interval $(a, b)$, with $x_* \in (a, b)$. Under that assumption,
  $|f^{(m)}(x)|$ need not be bounded on $(a, b)$ nor attain a maximum over the open interval
  $(a, b)$, so the factor $\max_{x \in (a, b)} |f^{(m)}(x)|$ used in the remainder bounds (lines
  371, 551, and 768) need not exist.
- **Formal counterexample**:
  - `CenteredFD.erratum_open_interval_max_counterexample`
    (`Papers/arxiv_2609_15831/Examples.lean`), taking $f(x) = x^{-1}$ on $(0, 1)$ with
    $x_* = 1/2 \in (0, 1)$: $f$ is $C^\infty$ on $(0, 1)$ and $f^{(m)}(1/2) \neq 0$ for every
    $m \in \mathbb{N}$, yet $|f^{(m)}|((0, 1))$ is unbounded above for every $m \in \mathbb{N}$.
- **Amended statements**:
  - `CenteredFD.standard_convergence_lagrange_bound`
    (`Papers/arxiv_2609_15831/StandardConvergence.lean`) restricts the Lagrange-remainder supremum
    to any compact subinterval $[a_1, b_1] \subset (a_0, b_0)$ with $a_1 < x_0 < b_1$ (which
    contains all stencil nodes $x_0 + a_n h$ for sufficiently small $h > 0$ via
    `CenteredFD.stencil_mem_Icc_eventually`), where continuity of $|f^{(N)}|$ ensures boundedness
    and maximum attainment.
  - For the exact $\Theta$ convergence proofs (`CenteredFD.superconvergence_odd_deriv_even_stencil`,
    `CenteredFD.superconvergence_even_deriv_odd_stencil`, and
    `CenteredFD.matching_parity_convergence` in `Papers/arxiv_2609_15831/Superconvergence.lean`),
    using the Peano remainder (`CenteredFD.fdApprox_scaledWeights_error_leading_isLittleO` and
    `CenteredFD.fdApprox_fdWeights_error_isTheta_succ_of_moments`) avoids open-interval derivative
    extrema altogether and assumes only sharp $C^{k+r}$ regularity.

## Source & Attribution

- **Title**: Superconvergence of Centered Finite Difference Approximations
- **Authors**: Mario J. Bencomo, Joseph Igot, Emma Maltes
- **Source**: [arXiv:2609.15831v1](https://arxiv.org/abs/2609.15831) (`arXiv:2609.15831`, staged
  LaTeX source `main.tex` dated February 7, 2026; arXiv publication
  date `2026-09-14` per `SOURCE_LICENSE.txt`; no sub-version tag
  `vN` is present in the staged metadata)
- **Copyright**: Copyright © 2026 Mario J. Bencomo, Joseph Igot, Emma Maltes (retained under the
  source license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [License Deed](https://creativecommons.org/licenses/by/4.0/) |
  [Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: In accordance with Section 5 of the CC BY 4.0 legal code, the source
  work and this adapted formalization are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2609_15831.lean`,
  `Papers/arxiv_2609_15831/*.lean`, and supporting generalized Vandermonde theory in
  `PaperLib/LinearAlgebra/Determinant/GeneralizedVandermonde.lean`) and companion documentation
  (`README.md`) are an AI-generated mathematical formalization adapted from the source
  preprint.
- **Non-Endorsement**: Neither the original authors nor the licensors endorse this adapted work or
  its maintainers.

## Scope

This formalization covers all formal definitions, lemmas, theorems, concrete scheme formulas,
uniform stencil families, and analytical benchmark statements in `main.tex`
(`arXiv:2609.15831`):

- **Appendices A & B**: right-neighborhood characterizations of $\mathcal{O}$ and $\Theta$,
  dominant-term $\Theta$ criterion, square Vandermonde determinant/invertibility, and generalized
  Vandermonde nonsingularity (`Matrix.det_genVandermonde_ne_zero` in
  `PaperLib/LinearAlgebra/Determinant/GeneralizedVandermonde.lean` via Descartes' rule of
  signs) with row-replacement dot-product nonvanishing.
- **Section 2.1 (Standard Convergence)**: finite difference operator $D^k f(x_*)$, rescaled
  stencil-size-independent weights $\tilde c$, Lagrange- and Peano-remainder Taylor expansions,
  polynomial exactness, existence and uniqueness of weights achieving $\mathcal{O}(h^{N-k})$,
  and explicit Section 2.1 forward and centered formulas.
- **Sections 2.2–2.3 & Section 4 Table 3 (Centered Stencils & Parity Classification)**: centered vs.
  balanced stencils, symmetric and skew-symmetric weights, midpoint deletion, parity-moment
  identities, superconvergence of order $\Theta(h^{N-k+1})$ for opposite parity $(k, N)$,
  non-superconvergence of order $\Theta(h^{N-k})$ for matching parity $(k, N)$ (including
  $c_0 = 0$ reduction when both $k, N$ are odd and zeroth-derivative exactness when $k = 0$ on
  odd-centered stencils), and the unified 4-case parity classification.
- **Section 3 (Schemes and Analytical Benchmark)**: formalization of Table 1 uniform stencils
  `F2`–`F5` and `C2`–`C9`, a complete proof of 1st-order $\Theta(h^1)$ convergence for forward
  stencils $(0 = a_0 < a_1 < \cdots < a_k)$, odd-derivative overlap between $(2M+1)$-point and
  $(2M)$-point centered schemes (`C2`/`C3` and `C4`/`C5`), and exact $\Theta(h^r)$ convergence rates
  for the test function $f(x) = \cos(\pi x)$ at $x_* = 0.3$.

One boundary of the compiled source is reflected explicitly in the formalization:

- **Empirical MATLAB experiments**: The MATLAB convergence plots in Figure 1 and IEEE
  floating-point refinement-rate values in Table 2 (,
  , Section 3.2), including floating-point loss-of-significance
  deviations at small $h$, are numerical software benchmarks rather than formal mathematical theorems
  and lie outside formal proof scope.

Every declaration in `Papers.arxiv_2609_15831` and
`PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde` is proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, no custom axioms, and no
external theorem pillars. Two proof-step discrepancies identified in `main.tex` are documented with
formal Lean counterexamples and amended statements in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Appendix A | `Papers/arxiv_2609_15831/AsymptoticsAndVandermonde.lean` | `CenteredFD.isBigO_nhdsGT_iff`, `CenteredFD.isTheta_nhdsGT_iff`, `CenteredFD.isTheta_rpow_of_bounded_rem`, `CenteredFD.isTheta_pow_of_bounded_rem`, `CenteredFD.isTheta_abs_add_isLittleO_pow` |
| Appendix B & row-replacement lemma | `Papers/arxiv_2609_15831/AsymptoticsAndVandermonde.lean`, `PaperLib/LinearAlgebra/Determinant/GeneralizedVandermonde.lean` | `CenteredFD.rectVanderMatrix`, `CenteredFD.vanderMatrix`, `CenteredFD.isUnit_vanderMatrix_iff`, `Matrix.genVandermonde`, `Matrix.det_genVandermonde_ne_zero`, `CenteredFD.genVanderMatrix`, `CenteredFD.isUnit_genVanderMatrix`, `CenteredFD.dotProduct_pow_ne_zero_of_genVanderMatrix` |
| Section 2.2 | `Papers/arxiv_2609_15831/CenteredStencil.lean` | `CenteredFD.IsCenteredStencil`, `CenteredFD.IsSymmetricCoeffs`, `CenteredFD.IsSkewSymmetricCoeffs`, `CenteredFD.IsBalancedStencil`, `CenteredFD.balanced_not_centered_witness`, `CenteredFD.removeMidIdx`, `CenteredFD.sum_even_*`, `CenteredFD.sum_odd_*` |
| Section 2.1 (, , , , –, ) | `Papers/arxiv_2609_15831/StandardConvergence.lean` | `CenteredFD.fdApprox`, `CenteredFD.scaledWeights`, `CenteredFD.fdWeights`, `CenteredFD.fdWeights_unique`, `CenteredFD.fdApprox_fdWeights_polynomial_eq`, `CenteredFD.standard_convergence_weights_unique`, `CenteredFD.standard_convergence`, `CenteredFD.standard_convergence_lagrange_eq`, `CenteredFD.standard_convergence_lagrange_bound`, `CenteredFD.standard_convergence_nonunique_fixed_fn` |
| Sections 2.2–2.3 & Section 4 (, , , , unlabelled Matching-Parity Theorem, Table 3 ) | `Papers/arxiv_2609_15831/Superconvergence.lean` | `CenteredFD.insertMidZero`, `CenteredFD.fdApprox_oddStencil_eq_removeMidIdx`, `CenteredFD.reducedOddSystem_fdWeights`, `CenteredFD.superconvergence_odd_deriv_even_stencil`, `CenteredFD.reducedEvenSystem_fdWeights`, `CenteredFD.superconvergence_even_deriv_odd_stencil`, `CenteredFD.fdApprox_fdWeights_zero_oddCentered_eq`, `CenteredFD.nonSuperconvergence_odd_deriv_odd_stencil`, `CenteredFD.reducedEvenEvenSystem_fdWeights`, `CenteredFD.nonSuperconvergence_even_deriv_even_stencil`, `CenteredFD.matching_parity_convergence`, `CenteredFD.centered_fd_accuracy_classification` |
| Section 2.1 examples, Section 3.1–3.2 & Table 1, `## Formalization Notes` witnesses | `Papers/arxiv_2609_15831/Examples.lean` | `CenteredFD.forwardUniformStencil`, `CenteredFD.centeredEvenUniformStencil`, `CenteredFD.centeredOddUniformStencil`, `CenteredFD.fdApprox_forwardTwo_one`, `CenteredFD.fdApprox_centeredTwo_one`, `CenteredFD.fdApprox_centeredThree_two`, `CenteredFD.fdApprox_centeredOddUniform_eq_evenUniform_of_odd`, `CenteredFD.forward_fd_first_order_convergence`, `CenteredFD.iteratedDeriv_cosPi_threeTenths_ne_zero`, `CenteredFD.cosPi_centered_fd_classification`, `CenteredFD.cosPi_forwardUniform_exact`, `CenteredFD.erratum_*` |

## Verification

- Build: `lake build`
- Lint: `lake exe runLinter --no-build`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2609_15831'`
