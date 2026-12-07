# Even-Intersecting Families of Permutations (`arXiv:2609.21645v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the preprint:

> Anirban Banerjee, Abisek Dewan, Rajiv Mishra,
> *Even-Intersecting Families of Permutations*, `arXiv:2609.21645v1`,
> `main.tex` (`CC BY 4.0`).

## Source & Attribution

- **Title**: *Even-Intersecting Families of Permutations*
- **Author(s)**: Anirban Banerjee, Abisek Dewan, Rajiv Mishra
- **Copyright**: Copyright © 2026 Anirban Banerjee, Abisek Dewan, Rajiv Mishra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.21645v1 (`arXiv:2609.21645v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalization notes**: See [Formalization Notes](#formalization-notes) below.
- **Namespace**: All paper-specific declarations live inside `namespace Papers.arxiv_2609_21645`, exported through [Papers/arxiv_2609_21645.lean](Papers/arxiv_2609_21645/).
- **Informal background remarks**: Problem 5.12 of Cameron–Deza–Frankl ($M(n) \le n!!$ for sufficiently large even $n$) is cited in the introduction as motivating background. Inside the proof of Theorem 1, the authors also note a candidate dual point supported on even partitions $2\nu$ together with computational SageMath checks for $n = 6\text{--}16$, noting that proving its optimality remains open; the proof of Theorem 1 proceeds instead via Theorem 7.

## Formalization Notes

- **Lemma 3.4 (in-proof display typo)**: In the proof of Lemma 3.4, two intermediate displays for the minor $M_{i,1}$ write $t^{d-\delta_i}$ instead of $t^{d+\delta_i}$ (since $k_i = \ell - \delta_i$ and $d = n - \ell$, the exponent is $n - k_i = d + \delta_i$). The statement of Lemma 3.4 itself has the correct exponent $t^{d+\delta_i}$, which is formalized and proved directly in `JacobiTrudiLaplace.lean`.
- **Nonempty partition conventions (Lemmas 3.4 and 3.5)**: In the source preprint, partitions $\lambda \vdash n$ and $\tau \vdash m$ are implicitly nonempty ($n > 0$, $m > 0$). Because Lean's `Nat.Partition 0` contains the empty partition, the formalized statements in `JacobiTrudiLaplace.lean` and `AddOneBoxRatio.lean` explicitly record the positivity hypotheses (`0 < n` / `0 < m`).

## Module Structure

### Paper Formalization (`Papers/arxiv_2609_21645/`)

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [Papers/arxiv_2609_21645.lean](Papers/arxiv_2609_21645/) | Root export module importing all 12 submodules below. |
| [Defs.lean](Papers/arxiv_2609_21645/Defs.lean) | Core objects: `permInter`, `IsEvenIntersecting`, `maxEvenIntersecting` ($M(n)$), `oddFixedPermSet` ($O_n$), `oddFixedCayleyGraph` ($\mathrm{Cay}(S_n, O_n)$), `oddFixedPartitions` ($\mathcal{O}_n$), `firstRowLen`, `tailSum`, `tailPartition`, `truncExp`, `fixedPointTransform` ($\Phi_\lambda$), `phiSeriesCoeff` ($A_{\lambda,j}$), `cdfCharSum` ($S(n)$). |
| [CameronDezaFrankl.lean](Papers/arxiv_2609_21645/CameronDezaFrankl.lean) | `IsLIntersecting`, `maxLIntersecting`, full proof of `cameron_deza_frankl_bound` via `ZMod p` polynomial spans, integer-to-`ℚ` rank lift, and Specht stabilizer vanishing (Section 1), plus even (`maxEvenIntersecting_le_cdfCharSum`) and odd (`cdf_odd_sum_eq`, `maxEvenIntersecting_le_odd`) specializations. |
| [FixedPointTransform.lean](Papers/arxiv_2609_21645/FixedPointTransform.lean) | Uniform truncated exponential asymptotics (Lemma 3.1), truncated cycle-index identity (Equation (3)), series expansion `fixedPointTransform_one_add` (Lemma 3.2), and horizontal-strip bounds (Lemma 3.3). |
| [JacobiTrudiDet.lean](Papers/arxiv_2609_21645/JacobiTrudiDet.lean) | General polynomial Vandermonde determinant (Lemma 2.5), beta numbers, and Jacobi–Trudi determinant formula `fixedPointTransform_eq_det_truncExp` (Lemma 3.4). |
| [JacobiTrudiLaplace.lean](Papers/arxiv_2609_21645/JacobiTrudiLaplace.lean) | Column-difference reduction, Laplace expansion `fixedPointTransform_eq_sum_jtCoeff`, `jtCoeff_pos`, and `jtCoeff_zero_eq` (Lemma 3.4). |
| [AddOneBoxRatio.lean](Papers/arxiv_2609_21645/AddOneBoxRatio.lean) | Hook-length product ratio formula `addBoxRatio_eq_prod` (Equation (8)) and inductive bound `addBoxRatio_le` (Lemma 3.5). |
| [JtCoeffRatioBounds.lean](Papers/arxiv_2609_21645/JtCoeffRatioBounds.lean) | Ratio estimates `jtCoeff_div_zero_le_addBoxRatio`, `jtCoeff_div_zero_le_of_jtDelta_le_half`, and `jtCoeff_div_zero_le_two_pow_div_factorial` (Lemma 3.6). |
| [OptimizationBound.lean](Papers/arxiv_2609_21645/OptimizationBound.lean) | Dual averaging on $\mathcal{O}_n$, `weightSumZ_ge_quarter_exp_scaleY` (Claim 7.1), `firstRowLen_lt_of_dualNegExpectation_pos` (Claim 7.2), and `dual_opt_bound_even` / `dual_opt_bound_little_o` (Theorem 7). |
| [EvenWreathAndHoffman.lean](Papers/arxiv_2609_21645/EvenWreathAndHoffman.lean) | Even-$n$ wreath-product lower bound `doubleFactorial_le_maxEvenIntersecting` via $S_2 \wr S_{n/2}$, weighted normal Cayley eigenvalues `cayleyEigenvalue_oddConjWeights` (Lemma 2.4), mixed primal-dual LP duality, and Hoffman bridge `maxEvenIntersecting_le_of_dual_bound`. |
| [OddConstructions.lean](Papers/arxiv_2609_21645/OddConstructions.lean) | Two-cycle overlap `oddCycleOverlapFamily` and `loose_lower_bound` (Theorem 2), difference-set cycle family `diffSetCycleFamily`, $(13, 4, 1)$ benchmark ($M(17) \ge 169$), `singerSet_exists` (Lemma 4.1), and `tight_lower_bound` (Theorem 3). |
| [AppendixCDF.lean](Papers/arxiv_2609_21645/AppendixCDF.lean) | Proof of Appendix A (Lemma A.1): upper and lower factorial-binomial bounds on $S(2m)$ (`cdfCharSum_two_mul_bounds`, `cdfCharSum_two_mul_doubleFactorial_bounds`) and asymptotic `cdfCharSum_asymptotic`. |
| [EvenMain.lean](Papers/arxiv_2609_21645/EvenMain.lean) | Theorem 1 (`even_main_result`, `even_upper_bound`, `even_upper_bound_little_o`), `even_cdf_full_bound`, exponential improvement `even_improvement_over_cdf`, small-$n$ sanity benchmarks ($M(1) = 1$, $M(2) = 2$, $8 \le M(4)$, $169 \le M(17) \le 257$), and `even_odd_bounds_summary`. |

### Reusable Library Modules (`PaperLib/`)

Paper-independent combinatorial and spectral prerequisites proved under standard Lean axioms and imported directly:

* `PaperLib.Combinatorics.BlockDesign.SingerDifferenceSet`: additive shift-intersection characterizations of `Finset.IsDifferenceSet` and the shift-intersection corollary of Singer's planar difference-set theorem.
* `PaperLib.Combinatorics.SpectralGraph.NormalCayleyExtra`: weighted-adjacency and constant-row-sum bridges for real right-invariant walk matrices and extreme-eigenvalue character identifications for symmetric normal Cayley operators.
* `PaperLib.Combinatorics.SpectralGraph.WeightedHoffmanExt`: weighted Hoffman ratio bound and balanced-characteristic-vector eigenspace characterization for equality using `Matrix.HasConstRowSum`.
