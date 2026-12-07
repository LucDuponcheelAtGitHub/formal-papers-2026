# Formalization of `arXiv:2603.28047v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Rational arrival processes with strictly positive densities need not be Markovian**
by Oscar Peralta (`RAPnotMAP_Final.tex`, `arXiv:2603.28047v1`).

## Source & Attribution

- **Title**: *Rational arrival processes with strictly positive densities need not be Markovian*
- **Author(s)**: Oscar Peralta
- **Copyright**: Copyright © 2026 Oscar Peralta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28047 (`arXiv:2603.28047v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Every definition, lemma, proposition, conjecture, and theorem in `RAPnotMAP_Final.tex` (`arXiv:2603.28047v1`) is formalized. We record two clarifying notes:

1. **Proposition 8 (Section 5, `RAPnotMAP_Final.tex:603-618`, `arXiv:2603.28047v1`)**:
   - *Missing reachability hypothesis in the literal statement*: Proposition 8 is stated for an arbitrary nonnegative finite square matrix $\bm{C} \ge 0$ and nonnegative row vector $\bm{\alpha} \ge \bm{0}$ such that $b_k = \bm{\alpha} \bm{C}^k \bm{1}$ is bounded and $B(z) = \sum_{k=1}^\infty b_k z^k$ has a pole at $z_0$ with $|z_0| = 1$. However, the proof immediately begins (`RAPnotMAP_Final.tex:617`) by discarding all states unreachable from $\mathrm{supp}(\bm{\alpha})$ without loss of generality; while this preserves $(b_k)$ and $B(z)$, restricting $\bm{C}$ to its reachable principal submatrix can strictly decrease $\rho(\bm{C})$ and drop unreachable eigenvalues on the unit circle.
   - *Verified counterexamples without reachability (under standard Lean axioms)*:
     - `Papers.arxiv_2603_28047.counterexample_matrixObstruction_without_reachability` (and `Papers.arxiv_2603_28047.not_matrixObstruction_without_reachability`): taking $\bm{\alpha} = (1, 0)$ and $\bm{C} = \mathrm{diag}(1, 2)$ on $\mathrm{Fin}\,2$ gives $\bm{\alpha} \ge \bm{0}$, $\bm{C} \ge 0$, $b_k = 1$, generating function $B(z) = z / (1 - z)$ analytic on $\mathbb{C} \setminus \{1\}$ with pole $z_0 = 1$, and yet $\rho(\bm{C}) = 2 \ne 1$.
     - `Papers.arxiv_2603_28047.counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity` (and `Papers.arxiv_2603_28047.not_matrixObstruction_unit_eigenvalue_without_reachability`): taking $\bm{\alpha} = (1, 0, 0, 0)$ and the block-diagonal matrix $\mathrm{diag}(1, \bm{M})$ on $\mathrm{Fin}\,4$ with an unreachable $3 \times 3$ circulant block $\bm{M}$ (with row entries $8/7, 3/7, 0$) again gives $b_k = 1$ and $B(z) = z / (1 - z)$, yet $\rho(\bm{C}) \ge 11/7 \ne 1$ and $\mu = 13/14 + (3\sqrt{3}/14)i$ is a unit-modulus eigenvalue of $\bm{C}$ that is not a root of unity.
   - *Sharp repair and downstream use*:
     - Under the reachability assumption `∀ j, IsReachableFrom α C j`, all three parts (i)–(iii) hold (`Papers.arxiv_2603_28047.matrixObstruction_of_reachable`, with joint non-vacuity witnessed on the irreducible `2 × 2` swap matrix in `Papers.arxiv_2603_28047.nonvacuity_matrixObstruction_of_reachable`).
     - Without assuming global reachability, restricting $(\bm{\alpha}, \bm{C})$ to `reachableSet α C` preserves all moments (`matrixMoment_submatrixClass_reachableSet`), satisfies the obstruction on the reachable principal submatrix, and still proves that $z_0^{-1}$ is a root-of-unity eigenvalue of $\bm{C}$ (`Papers.arxiv_2603_28047.matrixObstruction_reachable_submatrix`), which establishes Theorem 9 (`no_equivalent_MAP`) with no reachability assumption on the candidate MAP matrix $\bm{C}_1$.

2. **Conjecture 1 (`RAPnotMAP_Final.tex:72-74`) and Proposition 5 (Section 3)**:
   - `TelekConjecture` formalizes the literal statement of Conjecture 1 ("$\bm{G}_0$ having a unique real eigenvalue of maximal real part", `HasUniqueRealMaxEigenvalue`), and `TelekConjectureSubprobability` formalizes Telek's subprobability integral bound (`≤ 1`). Because `counterexampleG0` satisfies the stronger condition `HasSimpleDominantRealEigenvalue` proved in Proposition 5 (`counterexampleG0_hasSimpleDominantRealEigenvalue`, implying `HasUniqueDominantRealEigenvalue` and `HasUniqueRealMaxEigenvalue`), the refutations (`not_telekConjecture`, `not_telekConjectureSubprobability`, `not_telekConjecture_conservative`, `not_telekConjecture_conservative_lebesgue`) hold under all three dominant-eigenvalue formulations and under exact conservation of mass (`IsConservativeArrival`).

## Module Architecture

Shared reusable foundations live in `PaperLib.Probability.PointProcess.ArrivalRepresentation`, `PaperLib.LinearAlgebra.Matrix.PeripheralSpectrum`, and `PaperLib.LinearAlgebra.Matrix.MomentGeneratingFunction`; the paper-specific development lives in:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2603_28047.Defs` | Canonical recalls of MAP/RAP definitions, `jointDensity`, `IsConservativeArrival`, and `AreEquivalentArrivals` from `PaperLib`, together with dominant-eigenvalue predicates (`HasUniqueRealMaxEigenvalue`, `HasUniqueDominantRealEigenvalue`, `HasSimpleDominantRealEigenvalue`), `iteratedPositiveIntegral`, `TelekConjecture`, `TelekConjectureSubprobability`, and the order-3 construction (`rotMat`, `couplingVec`, `counterexampleG0`, `counterexampleG1`, `counterexampleInit`, `counterexampleRep`, `positivityBound`). |
| `Papers.arxiv_2603_28047.DensityAndNormalisation` | Closed-form joint density (`jointDensity_counterexample_dot`, `jointDensity_counterexample`), row-sum conservation (`counterexampleRep_isConservative`), one-step marginalisation (`oneStep_normalisation`, `oneStep_normalisation_ge_two`), iterated normalisation (`full_normalisation`), and full `k`-dimensional Lebesgue product integral normalisation (`full_normalisation_volume_pi`). |
| `Papers.arxiv_2603_28047.PositivityAndSpectrum` | Strict positivity of all joint densities (`jointDensity_counterexample_pos`, `exists_positivity_bound`, `counterexampleRep_isRationalArrival`, `counterexampleRep_hasStrictlyPositiveDensities`) and dominant real eigenvalue `-1` of `G₀` (`counterexampleG0_charpoly`, `counterexampleG0_neg_one_dominant`, `counterexampleG0_hasSimpleDominantRealEigenvalue`, `counterexampleG0_hasUniqueDominantRealEigenvalue`, `counterexampleG0_hasUniqueRealMaxEigenvalue`). |
| `Papers.arxiv_2603_28047.BoundaryGeneratingFunction` | Origin moments `a_k = ν G₁^k 1` (`boundaryMoment`, `originSeq`, `originSeq_formula`, `originSeq_pos`, `originSeq_bounded`), explicit rational generating function `originGfRational`, disk series convergence (`hasSum_originSeq_eq_originGfRational`), and non-cancelling poles at `e^{±iφ}`. |
| `Papers.arxiv_2603_28047.MatrixObstruction` | Reachability (`IsReachableFrom`, `reachableSet`), Perron-root bound (`perronRoot_le_one_of_bounded_of_reachable`), sharp repair (`matrixObstruction_of_reachable`), reachable-subsystem theorem (`matrixObstruction_reachable_submatrix`), non-vacuity witness (`nonvacuity_matrixObstruction_of_reachable`), and counterexamples without reachability (`counterexample_matrixObstruction_without_reachability`, `not_matrixObstruction_without_reachability`, `counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity`, `not_matrixObstruction_unit_eigenvalue_without_reachability`). |
| `Papers.arxiv_2603_28047.NoMAP` | Theorem 9 (`no_equivalent_MAP_of_ne_zero`, `no_equivalent_MAP`), explicit parameter witnesses `φ₀ = π / √2` and `ε₀ = 1 / (2 (M(φ₀) + 1))`, and refutations `not_telekConjecture`, `not_telekConjectureSubprobability`, `not_telekConjecture_conservative`, and `not_telekConjecture_conservative_lebesgue`. |

## Source Correspondence

| Source Item | Lean Declaration(s) |
| :--- | :--- |
| Equation (1) | `jointDensity`, `jointDensity_zero_time`, `continuous_jointDensity` |
| Conjecture 1 | `TelekConjecture`, `TelekConjectureSubprobability`, `not_telekConjecture`, `not_telekConjectureSubprobability` |
| Equation (2) | `IsConservativeArrival`, `counterexample_rowSum_zero`, `not_telekConjecture_conservative`, `not_telekConjecture_conservative_lebesgue` |
| Equations (3)–(8) | `rotMat`, `couplingVec`, `counterexampleG0`, `counterexampleG1`, `counterexampleInit`, `counterexampleRep` |
| Lemma 2, Equation (9) | `jointDensity_counterexample_dot`, `jointDensity_counterexample` |
| Proposition 3, Equations (10)–(11) | `counterexampleRep_isConservative`, `oneStep_normalisation`, `oneStep_normalisation_ge_two`, `full_normalisation`, `full_normalisation_volume_pi` |
| Proposition 4 | `positivityBound`, `jointDensity_counterexample_pos`, `exists_positivity_bound`, `counterexampleRep_isRationalArrival`, `counterexampleRep_hasStrictlyPositiveDensities` |
| Proposition 5 | `counterexampleG0_charpoly`, `counterexampleG0_neg_one_dominant`, `counterexampleG0_hasSimpleDominantRealEigenvalue`, `counterexampleG0_hasUniqueDominantRealEigenvalue`, `counterexampleG0_hasUniqueRealMaxEigenvalue` |
| Equation (12) | `boundaryMoment`, `originSeq` |
| Lemma 6, Equation (13) | `originSeq_formula`, `originSeq_pos`, `originSeq_bounded` |
| Lemma 7, Equation (14) | `originGfRational`, `originGfNum`, `originGfDen`, `originGfRational_analyticOnNhd`, `hasSum_originSeq_eq_originGfRational`, `originGfRational_tendsto_top_exp_mul_I`, `originGfRational_tendsto_top_exp_neg_mul_I` |
| Proposition 8 | `Matrix.resolventGfPole_mem_spectrum`, `perronRoot_le_one_of_bounded_of_reachable`, `matrixObstruction_of_reachable`, `matrixObstruction_reachable_submatrix`, `nonvacuity_matrixObstruction_of_reachable`, `counterexample_matrixObstruction_without_reachability`, `not_matrixObstruction_without_reachability`, `counterexample_matrixObstruction_unit_eigenvalue_not_root_of_unity`, `not_matrixObstruction_unit_eigenvalue_without_reachability` |
| Theorem 9 | `no_equivalent_MAP_of_ne_zero`, `no_equivalent_MAP`, `telekCounterexampleRep_no_MAP`, `not_telekConjecture`, `not_telekConjectureSubprobability`, `not_telekConjecture_conservative`, `not_telekConjecture_conservative_lebesgue` |
