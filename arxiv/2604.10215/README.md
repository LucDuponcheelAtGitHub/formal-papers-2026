# Oblivious Subspace Injection Is Not Enough for Relative Error

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of Alex Townsend and Christopher Wang, *Oblivious Subspace Injection Is Not Enough for
Relative Error* (`arXiv:2604.10215v2`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Oblivious Subspace Injection Is Not Enough for Relative Error*
- **Author(s)**: Alex Townsend, Christopher Wang
- **Copyright**: Copyright © 2026 Alex Townsend, Christopher Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.10215 (`arXiv:2604.10215v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalizable definitions, propositions, theorems, and corollaries in Sections 1–5 of the
compiled source `OSI.tex` (`arXiv:2604.10215v2`) are formalized in
`Papers.arxiv_2604_10215` under standard Lean axioms, built on canonical matrix, Euclidean space,
$\ell_p$ space, measure-theoretic, pseudoinverse, least-squares, and SVD abstractions from
`Mathlib`, `TauCeti`, and `PaperLib`:

- **Definitions & Measurability (`Defs.lean`)**: Formalizes $(s, \alpha, \beta, \rho)$-OSE
  (`IsOSE`), its equivalence with `Matrix.IsObliviousSubspaceEmbedding` when
  $(\alpha, \beta) = (1 - \varepsilon, 1 + \varepsilon)$, Euclidean $(s, \alpha, \rho)$-OSI
  (`IsOSI`, Definition 1.1), $\ell_p$ $(s, \alpha, \rho)$-OSI$_p$ (`IsOSIp`, Section 5),
  subspace-dimension monotonicity, and measurability of continuous subspace distortion events.
- **Weak OSE from OSI (`WeakOSE.lean`)**: Proves that every $(s, \alpha, \rho)$-OSI is an
  $(s, \alpha, \alpha + s(1 - \alpha + \alpha\rho)/\tau, \rho + \tau)$-OSE for $0 < \tau < 1 - \rho$
  (Proposition 2.1) and constructs a sharp $(s, \alpha, 0)$-OSI witness achieving maximum Rayleigh
  quotient $\alpha + s(1 - \alpha)/q$ with probability $q$ (Proposition 2.2).
- **Sketch-and-Solve Least Squares (`LeastSquares.lean`)**: Constructs the $(1, 1, \rho)$-OSI
  counterexample with $\sqrt{2}$ residual blowup on an event of probability $\rho$ (Theorem 3.1) and
  the globally injective $(1, 1 - \varepsilon, 0)$-OSI counterexample with squared-residual blowup
  $1 + L^2/(1 + L)^2$ on an event of probability $\varepsilon / (2L)$ (Theorem 3.2), and proves the
  relative-error bound $1 + (1 - \alpha + \alpha\delta)/(4\alpha\eta)$ with probability
  $1 - \delta - \eta$ when lower injectivity holds on
  $\mathrm{span}(\mathrm{range}(A), b)$ (Proposition 3.3).
- **Randomized SVD (`RandomizedSVD.lean`)**: Defines the rangefinder approximation
  $\widetilde{A} = (A\Omega)(A\Omega)^+ A$ (`rsvdApprox`) and augmented right singular subspaces
  $W_j = \mathrm{span}(V_1, v_j)$ (`augmentedSingularSubspace`), constructs the
  $(1, 1, 1/2)$-OSI counterexample on $A = \mathrm{diag}(1, \tau)$ with Frobenius error ratio
  $\sqrt{2/(1 + \tau^2)}$ almost surely (Theorem 4.1), and proves the Frobenius-norm relative-error
  recovery under simultaneous injectivity on $W_j$ (Proposition 4.2) and under
  $(r + 1, \alpha, \rho)$-OSI (Corollary 4.3).
- **$\ell_p$ Regression (`LpRegression.lean`)**: Verifies $p$-isotropy of rescaled uniform
  coordinate sampling (`uniformSamplingSketch_pIsotropic`), proves the deterministic $\ell_p$
  sketch-and-solve approximation bound $1 + 2(\beta/\alpha)^{1/p}$ (Theorem 5.2), and deduces the
  probabilistic $(r, \alpha, \rho)$-OSI$_p$ approximation guarantees (Corollary 5.3).

Figures 1–3 in the preprint (`fig:osi-vs-ose-fixed-budget`, `fig:ls-osi-vs-ose-hist`, and
`fig:rsvd-osi-vs-ose-hist`) are empirical Monte Carlo histograms illustrating typical numerical
behavior and contain no mathematical theorems.

## Module Overview & Source Correspondence

| Source section & label | Lean module (`Papers/arxiv-2604.10215/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 1 (OSE & Definition 1.1) | `Defs.lean` | `IsOSE`, `IsOSE.to_isObliviousSubspaceEmbedding`, `IsOSI`, `IsOSI.prob_subspace_ge_of_finrank_le` |
| Section 2 (Proposition 2.1, Proposition 2.2) | `WeakOSE.lean` | `isOSE_of_isOSI`, `exists_isOSI_sharp_upper_distortion` |
| Section 3 (Theorem 3.1, Theorem 3.2, Proposition 3.3) | `LeastSquares.lean` | `exists_ls_counterexample`, `exists_ls_stronger_counterexample`, `ls_relative_error_of_subspace_injectivity`, `ls_relative_error_of_isOSI` |
| Section 4 (Theorem 4.1, Proposition 4.2, Corollary 4.3) | `RandomizedSVD.lean` | `rsvdApprox`, `augmentedSingularSubspace`, `finrank_augmentedSingularSubspace`, `exists_rsvd_counterexample`, `rsvd_relative_error_of_augmented_injectivity`, `rsvd_relative_error_of_isOSI` |
| Section 5 (Theorem 5.2, Corollary 5.3) | `LpRegression.lean` | `lpNormPow`, `lpNorm`, `IsOSIp`, `uniformSamplingSketch`, `uniformSamplingSketch_pIsotropic`, `deterministic_lp_sketch_and_solve`, `probabilistic_lp_sketch_and_solve`, `probabilistic_lp_sketch_and_solve_delta` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2604_10215'`
- `lake exe axioms --module 'Papers.arxiv_2604_10215'`
