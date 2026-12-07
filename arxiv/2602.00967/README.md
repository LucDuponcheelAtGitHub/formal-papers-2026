# Formalization of `arXiv:2602.00967v1` — Linear Operators and $K$-Positivity Preservers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Philipp J. di Dio, *"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), organized under `namespace Papers.arxiv_2602_00967`.

## Source & Attribution

- **Title**: *Linear Operators $T:\mathbb{R}[x_1,\dots,x_n]\to\mathbb{R}[x_1,\dots,x_n]$ and $K$-Positivity Preserver: A Short Review*
- **Author(s)**: Philipp J. di Dio
- **Copyright**: Copyright © 2026 Philipp J. di Dio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.00967 (`arXiv:2602.00967v1`); arXiv `math.FA` (2026-02-01); compiled TeX source `2026-01-13-DDG-ConfProc.tex`.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

All mathematical definitions, examples, lemmas, propositions, theorems, and corollaries across Sections 1–6 of `arXiv:2602.00967v1` (`2026-01-13-DDG-ConfProc.tex`) are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, zero axiomatized external theorems, and zero unproved conjecture hypotheses, over canonical shared carriers (`EuclideanSpace ℝ (Fin n)`, `MvPolynomial (Fin n) ℝ`, `MvPowerSeries (Fin n) ℝ`, `IsFrechetSpace`, `FrechetLie.IsRegularFrechetLieGroup`, `ProbabilityTheory.LevyTriplet`, and `ProbabilityTheory.levyKhintchineSemigroup`). Section 7 (*Summary*, lines 841–880) is expository prose, and line 836 notes as an open research question that explicitly characterizing non-degree-preserving generators remains open.

Statement and typographical discrepancies between `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`) and the Lean 4 formalization:

1. **Corollary 5.4 — Global resolvent invertibility and summation index (`2026-01-13-DDG-ConfProc.tex:684–689`)**:
   - *Global resolvent invertibility (`lines 688–689`)*: Although $\sum_{k=0}^\infty \frac{A^k}{k!} p$ and $\lim_{k \to \infty} (\mathbf{1} + k^{-1} A)^k p$ converge in the LF-space topology `MvPolynomialLF n ℝ` for every $A \in \mathfrak{g}$ and $p \in \mathbb{R}[x_1,\dots,x_n]$ (`hasSum_polyExp`, `tendsto_euler_polyExp` in [`ExponentialGenerators.lean`](Papers/arxiv_2602_00967/ExponentialGenerators.lean)), the global inverse $(\mathbf{1} - k^{-1} A)^{-k}$ fails to exist on $\mathbb{R}[x_1,\dots,x_n]$ whenever $n \ge 1$. For the Euler dilation operator $A = x_0 \partial_0 \in \mathfrak{g}$ (`eulerVarOp n hn`, `eulerVarOp_mem_polyExpGenSet`), $A(x_0^k) = k x_0^k$ gives $(\mathbf{1} - k^{-1} A)(x_0^k) = 0$ for every integer $k \ge 1$, proved under standard Lean axioms in `not_injective_one_sub_inv_smul_eulerVarOp` and `not_isUnit_one_sub_inv_smul_eulerVarOp` alongside the standing-hypothesis non-vacuity witness `exists_nondegenerate_polyExpGenSet_witness`. Following the motivating remark preceding Corollary 5.4 (`line 681`), `exists_isUnit_and_tendsto_resolvent_on_invariant_submodule` establishes the sharp repair on every finite-dimensional $A$-invariant subspace $V \le \mathbb{R}[x_1,\dots,x_n]$: there exists $K_0 \ge 1$ such that $\mathbf{1}_V - k^{-1} A|_V$ is invertible (`IsUnit`) for all $k \ge K_0$ and $((\mathbf{1}_V - k^{-1} A|_V)^{-1})^k v \to e^A v$ in `MvPolynomialLF n ℝ` for every $v \in V$.
   - *Summation index (`line 688`)*: The printed series $\sum_{k \in \mathbb{N}_0^n} \frac{A^k}{k!}$ uses the multi-index set $\mathbb{N}_0^n$ instead of the scalar iteration index $k \in \mathbb{N}_0$; formalized for $k \in \mathbb{N}_0$ in `hasSum_polyExp`.

2. **Theorem 6.6(ii) — Matrix codomain (`2026-01-13-DDG-ConfProc.tex:781`, )**:
   - The printed text writes $\Sigma = (\sigma_{i,j})_{i,j=1}^n \in \mathbb{R}^n$ with $\Sigma \succeq 0$ instead of $\Sigma \in \mathbb{R}^{n \times n}$; formalized with `Matrix (Fin n) (Fin n) ℝ` in `mem_constPosGeneratorSet_iff_levyMoments` and companion equivalences in [`DegreePreservingGenerators.lean`](Papers/arxiv_2602_00967/DegreePreservingGenerators.lean).

3. **Standing $\mathbb{N} = \{1, 2, \dots\}$ convention and Example 4.3 index (`2026-01-13-DDG-ConfProc.tex:217, 515`)**:
   - Throughout `arXiv:2602.00967v1`, $\mathbb{N}$ denotes $\{1, 2, 3, \dots\}$ and $\mathbb{N}_0$ denotes $\{0, 1, 2, \dots\}$. Because Lean's `ℕ` starts at `0`, theorems quantified over `n : ℕ` strictly generalize $n \ge 1$ wherever $n = 0$ also holds, while the two dimension-sensitive results explicitly isolate $n \ge 1$ (`hn : 0 < n`) and prove the $n = 0$ behavior separately (`exists_finiteMomentRankOp_eq_id_zero` vs. `not_exists_finiteMomentRankOp_eq_id` in [`PositivityPreservers.lean`](Papers/arxiv_2602_00967/PositivityPreservers.lean); `finite_constDiffModel_zero` vs. `isInfiniteDimRegularFrechetLieGroup_constDiffGroup` in [`ConstantCoeffLieGroup.lean`](Papers/arxiv_2602_00967/ConstantCoeffLieGroup.lean)).
   - In Example 4.3 (`line 515`), the printed inequality $l_i((x_i+a)^2) \ge 0$ stands for $l_i((x_1+a)^2) \ge 0$; [`PositivityPreservers.lean`](Papers/arxiv_2602_00967/PositivityPreservers.lean) proves the non-representability of `id` directly via the finite-dimensional range argument (`not_exists_finiteMomentRankOp_of_not_finite_range`, `lines 521–522`).

## Module Architecture

### Paper Formalization (`Papers/arxiv_2602_00967/`)

Root import module: [`Papers/arxiv_2602_00967.lean`](Papers/arxiv_2602_00967/).

| Module | Paper Coverage | Core Contents |
| :--- | :--- | :--- |
| [`ConesAndMoments.lean`](Papers/arxiv_2602_00967/ConesAndMoments.lean) | Sec. 1, Sec. 2.1 | `euclidPosCone`, `IsKMomentSequence`, `IsKMomentFunctional`, `rieszFunctional`, Euclidean Riesz–Haviland |
| [`PowerSeriesFrechet.lean`](Papers/arxiv_2602_00967/PowerSeriesFrechet.lean) | Sec. 2.2 (Part I, Ex. 2.1) | `mvPowerSeriesTruncSeminorm`, `isFrechetSpace_mvPowerSeries`, `mvPowerSeriesContinuousLinearEquivPi`, `powerSeriesPolyPairing` |
| [`PolynomialLF.lean`](Papers/arxiv_2602_00967/PolynomialLF.lean) | Sec. 2.2 (Part II) | `MvPolynomialLF`, `MvPolynomialLF.Stage`, `tendsto_ofMvPolynomial_atTop_nhds_iff`, `strongDualContinuousLinearEquivMvPowerSeries` |
| [`MultiIndexDeriv.lean`](Papers/arxiv_2602_00967/MultiIndexDeriv.lean) | Sec. 3 (Part I) | `Finsupp.multiChoose`, `multiChoose_inversion_iff`, `MvPolynomial.multiPDeriv`, `eval_add_euclideanSpace_eq_sum_multiPDeriv` |
| [`OperatorRepresentations.lean`](Papers/arxiv_2602_00967/OperatorRepresentations.lean) | Sec. 3 (Part II) | `diffSeriesOp`, `canonicalCoeff`, `existsUnique_canonicalRepr` (Thm 3.1), `mapsTo_restrictTotalDegree_iff_canonicalCoeff` (Lem 3.2), `exists_countable_rankOne_repr` (Lem 3.3), `IsDiagonalPolyOp` & `diagonalRepr_coeff_relations` (Cor 3.4) |
| [`PositivityPreservers.lean`](Papers/arxiv_2602_00967/PositivityPreservers.lean) | Sec. 4 | `IsKPositivityPreserver`, `IsPositivityPreserver` (Def 4.1), `finiteMomentRankOp` & `not_exists_finiteMomentRankOp_eq_id` (Ex 4.2–4.3), `frozenDiffOp` (Def 4.4), `isKPositivityPreserver_diffSeriesOp_iff` (Thm 4.5), `isPositivityPreserver_diffSeriesOp_iff` (Cor 4.6) |
| [`ExponentialGenerators.lean`](Papers/arxiv_2602_00967/ExponentialGenerators.lean) | Sec. 5 | `polyExpGenSet` & `polyExp` (Def 5.1), `mem_polyExpGenSet_iff_tfae` (Thm 5.2), `exists_hasEigenvalue_complexifyPolyOp` (Prop 5.3), `hasSum_polyExp` & `tendsto_euler_polyExp`, `eulerVarOp` counterexample & invariant-subspace resolvent repair (Cor 5.4) |
| [`ConstPositivityGenerators.lean`](Papers/arxiv_2602_00967/ConstPositivityGenerators.lean) | Sec. 6 (Part I) | `IsKPositivitySemigroupGenerator` (Def 6.1), `constDiffGroupSet` & `constDiffLieAlgSet` (Def 6.2), `constPosPreserverSet` & `constPosGeneratorSet` (Def 6.4), `multiConv`, `expConstSeq`, Prokhorov infinite divisibility |
| [`DegreePreservingPMP.lean`](Papers/arxiv_2602_00967/DegreePreservingPMP.lean) | Sec. 6 (Part II) | `IsPolyPositiveMaxPrinciple`, coercive resolvent characterization, `frozenZeroStripDiffOp`, frozen reduction `forall_isPositivityPreserver_polyExpSemigroup_iff_forall_frozen` |
| [`InfinitelyDivisibleGenerators.lean`](Papers/arxiv_2602_00967/InfinitelyDivisibleGenerators.lean) | Sec. 6 (Part III) | `invConstSeq`, `logConstSeq`, `constLogOp`, `mem_constPosGeneratorSet_tfae` (Thm 6.5), `rotTwoPiOp` sharpness witness |
| [`LevyMomentBasics.lean`](Papers/arxiv_2602_00967/LevyMomentBasics.lean) | Sec. 6 (Part IV) | `IsMomentLevyMeasure`, cutoff drift conversion, `levyGeneratorOpSeq`, multivariate Gaussian moment representation |
| [`LevyKhintchineMoments.lean`](Papers/arxiv_2602_00967/LevyKhintchineMoments.lean) | Sec. 6 (Part V) | Compound-Poisson and general Lévy–Khintchine forward moment representations and converse Lévy-measure moment finiteness |
| [`DegreePreservingGenerators.lean`](Papers/arxiv_2602_00967/DegreePreservingGenerators.lean) | Sec. 6 (Part VI) | `mem_constPosGeneratorSet_iff_levyMoments` (Thm 6.6), `forall_isPositivityPreserver_degreePreserving_iff_levyMoments` (Thm 6.7), `gbmOp`, `negLaplacianOp`, `negVarOp`, constant-shift invariance |
| [`ConstantCoeffLieGroup.lean`](Papers/arxiv_2602_00967/ConstantCoeffLieGroup.lean) | Sec. 2.3, Sec. 6 | `ConstDiffModel`, `ConstDiffLieAlg`, `ConstDiffGroup`, `constGroupExp`, `constGroupLog`, `isRegularFrechetLieGroup_constDiffGroup`, `isInfiniteDimRegularFrechetLieGroup_constDiffGroup` (Def 2.2, Thm 6.3) |

### Reusable Library Infrastructure (`PaperLib/`)

- [`PaperLib/Probability/Moments/MultivariateHaviland.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Moments/MultivariateHaviland.lean) — Multivariate positivity cones (`MvPolynomial.posCone`) and Riesz–Haviland representing measure theorem (`ProbabilityTheory.exists_isMvMomentMeasure_iff`).
- [`PaperLib/Analysis/LocallyConvex/Completion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/LocallyConvex/Completion.lean) — Locally convex completion API used in LF-space duality.
- [`PaperLib/Analysis/Complex/HalfPlaneStability/Preservers.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HalfPlaneStability/Preservers.lean) — Multi-index partial derivative operators (`MvPolynomial.multiPDeriv`) and composition/linearity lemmas.
- [`PaperLib/Probability/Distributions/MultivariateHermite/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Distributions/MultivariateHermite/Basic.lean) — Multi-index binomial coefficients (`Finsupp.multiChoose`), `Finsupp.multiFactorial`, and degree bounds for `MvPolynomial.multiPDeriv`.
- [`PaperLib/Analysis/MvPolynomial/FischerInner/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/MvPolynomial/FischerInner/Basic.lean) — Multi-index factorials (`MvPolynomial.multiFactorial`) and Fischer inner product identities.
- [`PaperLib/Analysis/Calculus/BastianiCalculus.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Calculus/BastianiCalculus.lean) — Michal–Bastiani directional derivatives and $C^k$ calculus on locally convex topological vector spaces (`BastianiDiff`).
- [`PaperLib/Geometry/Lie/FrechetManifold.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lie/FrechetManifold.lean) — Bastiani-smooth Fréchet manifolds, Fréchet Lie algebras, and Fréchet Lie groups (`FrechetLie`).
- [`PaperLib/Geometry/Lie/FrechetLieGroup.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Geometry/Lie/FrechetLieGroup.lean) — Fréchet path spaces `C(α, L)`, Riemann–Bochner interval integration, right evolution curves, Omori–Milnor–Schmeding regular Fréchet Lie groups (`FrechetLie.IsRegularFrechetLieGroup`), and the global abelian regularity theorem.
- [`PaperLib/Probability/LevyProcess/InfinitelyDivisible.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/LevyProcess/InfinitelyDivisible.lean) — Infinitely divisible probability measures (`ProbabilityTheory.IsInfinitelyDivisible`) on Euclidean spaces.
- [`PaperLib/Probability/LevyProcess/LevyKhintchineDecomp.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/LevyProcess/LevyKhintchineDecomp.lean) — Lévy–Khintchine triplets (`ProbabilityTheory.LevyTriplet`), Lévy measures (`ProbabilityTheory.IsLevyMeasure`), convolution semigroups (`ProbabilityTheory.levyKhintchineSemigroup`), and uniqueness (`ProbabilityTheory.existsUnique_levyTriplet_of_isInfinitelyDivisible`).

## Source Correspondence

| Source Item (`2026-01-13-DDG-ConfProc.tex`) | Primary Lean Declaration(s) |
| :--- | :--- |
| Sec. 1, $\mathrm{Pos}(K)$ (lines 192) | `euclidPosCone`, `euclidPosCone_eq_posCone_image` |
| Sec. 2.1, $K$-moment seq. / func. (lines 217–233) | `IsKMomentSequence`, `IsKMomentFunctional`, `isKMomentSequence_iff_rieszFunctional_nonneg`, `exists_nondegenerate_isKMomentSequence_and_functional` |
| Sec. 2.2, Ex. 2.1 (lines 243–258) | `mvPowerSeriesTruncSeminorm`, `withSeminorms_mvPowerSeriesTruncSeminorm`, `isFrechetSpace_mvPowerSeries_complex` |
| Sec. 2.2, $\mathbb{C}[[x]] \cong \mathbb{C}^{\mathbb{N}_0^n}$ & LF-space duality (lines 263–286) | `mvPowerSeriesContinuousLinearEquivPi`, `MvPolynomialLF`, `tendsto_ofMvPolynomial_atTop_nhds_iff`, `strongDualContinuousLinearEquivMvPowerSeries` |
| Sec. 2.3, Def. 2.2 (lines 295–315) | `FrechetLie.IsRegularFrechetLieGroup`, `FrechetLie.IsInfiniteDimRegularFrechetLieGroup`, `contDiff_one_curve_constDiffGroup_iff` |
| Sec. 3, Thm. 3.1 (lines 333–344) | `existsUnique_canonicalRepr`, `canonicalCoeff`, `canonicalReprLinearEquiv` |
| Sec. 3, Lem. 3.2 (lines 355–368) | `mapsTo_restrictTotalDegree_diffSeriesOp_iff`, `mapsTo_restrictTotalDegree_iff_canonicalCoeff` |
| Sec. 3, Lem. 3.3 (lines 374–391) | `exists_countable_rankOne_repr` |
| Sec. 3, Cor. 3.4 (lines 406–438) | `IsDiagonalPolyOp`, `isDiagonalPolyOp_iff_existsUnique_diffSeriesOp`, `diagonalRepr_coeff_relations` |
| Sec. 4, Def. 4.1 & $K = \emptyset$ (lines 453–477) | `IsKPositivityPreserver`, `IsPositivityPreserver`, `isKPositivityPreserver_empty` |
| Sec. 4, Ex. 4.2 (lines 480–492) | `finiteMomentRankOp`, `isKPositivityPreserver_finiteMomentRankOp`, `exists_nondegenerate_finiteMomentRankOp` |
| Sec. 4, Ex. 4.3 (lines 498–522) | `isKPositivityPreserver_id`, `not_exists_finiteMomentRankOp_eq_id`, `exists_finiteMomentRankOp_eq_id_zero` |
| Sec. 4, Def. 4.4 (lines 528–543) | `frozenDiffOp`, `eval_frozenDiffOp_self` |
| Sec. 4, Thm. 4.5 (lines 549–568) | `isKPositivityPreserver_diffSeriesOp_iff`, `eval_frozenDiffOp_eq_integral_of_isKMomentRepresentingMeasure`, `exists_nondegenerate_frozenDiffOp_integral` |
| Sec. 4, Cor. 4.6 (lines 577–596) | `isPositivityPreserver_diffSeriesOp_iff`, `eval_frozenDiffOp_eq_integral_univ` |
| Sec. 5, Def. 5.1 (lines 622–630) | `HasPolyExpAt`, `polyExpGenSet`, `polyExp`, `polyExpSemigroup` |
| Sec. 5, Thm. 5.2 (lines 636–661) | `mem_polyExpGenSet_iff_tfae` |
| Sec. 5, Prop. 5.3 (lines 667–678) | `complexifyPolyOp`, `exists_hasEigenvalue_complexifyPolyOp` |
| Sec. 5, Cor. 5.4 (lines 684–689) | `hasSum_polyExp`, `tendsto_euler_polyExp`, `eulerVarOp`, `not_isUnit_one_sub_inv_smul_eulerVarOp`, `exists_isUnit_and_tendsto_resolvent_on_invariant_submodule`, `exists_nondegenerate_polyExpGenSet_witness` |
| Sec. 6, Def. 6.1 (lines 701–704) | `IsKPositivitySemigroupGenerator`, `IsPositivitySemigroupGenerator` |
| Sec. 6, Def. 6.2 (lines 710–719) | `constDiffGroupSet`, `constDiffLieAlgSet`, `ConstDiffGroup`, `ConstDiffLieAlg` |
| Sec. 6, Thm. 6.3 (lines 722–732) | `isInfiniteDimRegularFrechetLieGroup_constDiffGroup`, `constDiffGroup_isCommutativeRegularFrechetLieGroup`, `hasSum_constGroupExp`, `hasSum_constGroupLog` |
| Sec. 6, Def. 6.4 (lines 738–749) | `constPosPreserverSet`, `constPosGeneratorSet` |
| Sec. 6, Thm. 6.5 (lines 755–768) | `mem_constPosGeneratorSet_tfae`, `exists_nondegenerate_constPosGeneratorSet` |
| Sec. 6, Thm. 6.6 (lines 774–796) | `mem_constPosGeneratorSet_iff_levyMoments`, `isPositivitySemigroupGenerator_constDiffOp_iff_levyMoments` |
| Sec. 6, Thm. 6.7 (lines 806–833) | `forall_isPositivityPreserver_degreePreserving_iff_levyMoments`, `forall_isPositivityPreserver_degreePreserving_iff_forall_exists`, `isPositivitySemigroupGenerator_degreePreserving_iff_forall_exists` |

## Verification

Build the full formalization and verify linter, axiom, and module-system hygiene from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2602_00967'
```
