# On Feasibility Problems with Spectral Constraints (`arXiv:2607.09254v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, spectral projection theorems, polyhedral
spectral constraint sets, matrix convexity/non-convexity results, alternating projection
algorithm, and Douglas–Rachford / ADMM splitting equivalences from Shravan Mohan,
*"On feasibility problems with spectral constraints"* (`arXiv:2607.09254v1`), verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The formalization of `paper.tex` (`arXiv:2607.09254v1`) incorporates
two minor hypothesis refinements where the unguarded statements in the preprint admit boundary
counterexamples:

1. **Matrix uniqueness of the spectral projection when `σ_r(A) = 0`**
   (Section 2, Footnote 1):
   - *Preprint statement*: Footnote 1 states that the matrix minimizer `X⋆` of the spectral
     projection problem (3) is unique whenever the singular values of `A` are
     distinct.
   - *Clarification and counterexample*: Even when all `r = min(m, n)` singular values of `A` are
     strictly decreasing (`σ_1(A) > ⋯ > σ_r(A) ≥ 0`), the smallest singular value `σ_r(A)` may
     vanish while the projected vector `t⋆ = P_S(σ(A))` has `t⋆_r > 0`. In that case, flipping the
     sign of the `r`-th right singular vector leaves `A` invariant (`0 · v_r = 0 · (-v_r)`) but
     changes `t⋆_r u_r v_rᵀ` to `-t⋆_r u_r v_rᵀ`, yielding distinct matrix minimizers.
   - *Formalization*: `footnote1_counterexample_zero_singular_value` in
     [`Papers/arxiv_2607_09254/SpectralProjection.lean`](Papers/arxiv_2607_09254/SpectralProjection.lean) constructs an
     explicit `2 × 2` diagonal matrix `A = diag(2, 0)` with distinct singular values `2 > 0` and
     an admissible spectral set `S` admitting two distinct minimizers `diag(2, 1)` and
     `diag(2, -1)`. Adding strict positivity `∀ i, 0 < σ_i(A)` alongside distinct singular values
     restores uniqueness (`spectralProj_unique_matrix_of_strictAnti_pos`), while spectral uniqueness
     `σ(X⋆) = P_S(σ(A))` holds unconditionally (`spectralProj_unique_spectrum`).

2. **Monotone gap inequality at index `k = 0` when `A₀ ∉ K`**
   (Section 4, Proposition 5):
   - *Preprint statement*: Proposition 5 states that for any closed convex sets `K, C` and any
     starting point `A_0`,
     `‖A_{k+1} - X_{k+1}‖ ≤ ‖A_{k+1} - X_k‖ ≤ ‖A_k - X_k‖`
     so the gap `‖A_k - X_k‖` is non-increasing for all `k ≥ 0`.
   - *Clarification and counterexample*: The proof uses `A_k ∈ K` as a competitor in the
     nearest-point inequality for `A_{k+1} = P_K(X_k)`, which holds for every `k ≥ 1` (since
     `A_k` is the output of `P_K` for `k ≥ 1`), but need not hold at `k = 0` when `A_0 ∉ K`.
     When `A_0 ∉ K`, the initial step `A_1 = P_K(X_0)` can increase the distance to `X_0` and
     increase the gap `‖A_1 - X_1‖ > ‖A_0 - X_0‖`.
   - *Formalization*: `prop_gap_k0_counterexample` in
     [`Papers/arxiv_2607_09254/AlternatingProjections.lean`](Papers/arxiv_2607_09254/AlternatingProjections.lean) exhibits
     an explicit `1 × 1` example with `K = {[[1]]}`, `C = {[[0]]}`, and `A_0 = [[0]] ∉ K`, where
     `‖A_0 - X_0‖ = 0 < 1 = ‖A_1 - X_0‖ = ‖A_1 - X_1‖`. The amended proposition is proved both
     for all `k ≥ 1` with arbitrary `A_0` (`monotone_gap_of_ge_one`, `apGap_antitone_on_pos`) and
     for all `k ≥ 0` under the hypothesis `A_0 ∈ K` (`monotone_gap_of_mem`,
     `apGap_antitone_of_mem`).

## Source & Attribution

- **Title**: *On feasibility problems with spectral constraints*
- **Author(s)**: Shravan Mohan
- **Copyright**: Copyright © 2026 Shravan Mohan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09254 (`arXiv:2607.09254v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, theorems, propositions, algorithm
specifications, structural constraint families, constraint metrics, applications, and splitting
equivalences in `paper.tex` (`arXiv:2607.09254v1`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Spectral sets, von Neumann's trace inequality, and the spectral projection identity**
  (Section 2): admissible spectral sets on the ordered nonnegative cone,
  orthogonal invariance of induced matrix spectral sets, von Neumann's trace inequality and
  simultaneous SVD equality characterization (Theorem 1), the spectral projection identity
  (Theorem 2), minimizer characterization, spectral uniqueness, matrix uniqueness under
  strictly decreasing positive singular values, and a `2 × 2` counterexample when the smallest
  singular value of `A` is zero (see `## Formalization Notes`).
- **Polyhedral spectral constraints and convexity dichotomy** (Section 1 & Section 3):
  all seven polyhedral spectral sets (condition number, spectral spread,
  two-sided singular-value box, weighted nuclear-norm cap, arbitrary polyhedron, Lipschitz
  spectrum, and spectral simplex), their polyhedrality and admissibility, convexity of the
  induced matrix set for Ky Fan and antitone weighted nuclear-norm caps, necessary and sufficient
  antitone characterization for strictly positive weights, and non-convexity of the induced
  matrix set for lower-bounded spectral constraints.
- **Alternating projections and monotone gap** (Section 4 & Section 7):
  nearest-point projectors, Hilbert metric projection specialization, the
  alternating projection iteration (11) and finite-horizon early-stopping algorithm
  (Algorithm 1), the repaired monotone gap inequality (Proposition 5) for `k ≥ 1` (and
  for all `k ≥ 0` when `A₀ ∈ K`) together with a `1 × 1` counterexample at `k = 0` when `A₀ ∉ K`
  (see `## Formalization Notes`), near-feasibility residual bounds, and achievable upper bounds on plateau
  values (Observation `(O3)`).
- **Structural sets, constraint metrics, and applications** (Section 5 & Appendix A):
  affine-plus-box (`affineBoxMatrixSet` and general linear-operator `linearBoxMatrixSet`) and
  anisotropic Frobenius ellipsoid matrix sets, all seven scalar spectral constraint metrics `φ(A)`,
  and the four applications (condition-number preconditioning, weighted nuclear-norm low-rank
  recovery, singular-value gain shaping with contraction stability, and spectrum shaping /
  whitening).
- **Douglas–Rachford and ADMM splitting** (Appendix B): reflection and
  averaged reflection operators, Douglas–Rachford (15) and consensus ADMM
  (16) iterations, penalty-parameter invariance, exact equivalence of ADMM to
  dual Douglas–Rachford, and reduction of both schemes to alternating projections when the dual
  offset vanishes.

Empirical solver timings, parameter-sweep trajectories, and summary figures in Sections 5–6
(`Figures 1–2` and `Table 1`) describe numerical experiments on specific random seeds and are
captured here through their underlying mathematical definitions and properties rather than solver
benchmarks.

## Module Map

- [`Papers/arxiv_2607_09254/SpectralProjection.lean`](Papers/arxiv_2607_09254/SpectralProjection.lean): ordered
  nonnegative cone, sorting, admissible spectral sets, von Neumann's trace inequality
  (`vonNeumann_trace_ineq`, `vonNeumann_trace_eq_iff_simultaneous_svd`), the spectral projection
  identity (`spectralProjectionIdentity`), uniqueness theorems, and the Footnote 1 zero-singular-value
  counterexample (`footnote1_counterexample_zero_singular_value`).
- [`Papers/arxiv_2607_09254/PolyhedralSpectralSets.lean`](Papers/arxiv_2607_09254/PolyhedralSpectralSets.lean): the seven
  polyhedral spectral sets, polyhedrality and admissibility proofs, convexity of Ky Fan and
  antitone weighted nuclear-norm matrix sets (`convex_spectralMatrixSet_weightedCap_iff`), and
  non-convexity proofs for condition number, uniform box, spread, Lipschitz spectrum, and
  spectral simplex.
- [`Papers/arxiv_2607_09254/AlternatingProjections.lean`](Papers/arxiv_2607_09254/AlternatingProjections.lean):
  nearest-point projectors, alternating projection sequences (`apA`, `apX`), early-stopping loop
  (`apAlgorithm`), repaired monotone gap theorems (`monotone_gap_of_ge_one`,
  `monotone_gap_of_mem`), `k = 0` counterexample (`prop_gap_k0_counterexample`), near-feasibility
  bounds, and plateau achievable upper bounds (`observation_O3_achievable_upper_bound`).
- [`Papers/arxiv_2607_09254/StructuralSetsAndMetrics.lean`](Papers/arxiv_2607_09254/StructuralSetsAndMetrics.lean):
  `affineBoxMatrixSet`, `linearBoxMatrixSet`, `frobeniusEllipsoidMatrixSet`, the seven spectral
  constraint metrics, and the four applications in Appendix A (`preconditioningFeasible`,
  `wnnmFeasible`, `gainShapingFeasible`, and whitening characterizations).
- [`Papers/arxiv_2607_09254/DouglasRachfordADMM.lean`](Papers/arxiv_2607_09254/DouglasRachfordADMM.lean): Douglas–Rachford
  splitting (`drStepOp`, `drZ`, `drY`, `drX`), consensus ADMM (`admmStep`, `admmState`),
  penalty invariance (`admm_penalty_invariance`), ADMM-to-dual-DR equivalence
  (`admm_eq_dual_dr_succ`), and reduction to alternating projections.
