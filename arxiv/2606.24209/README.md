# Formalization of *On normality and $\varphi$-normality of holomorphic functions in several complex variables*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On normality and $\varphi$-normality of holomorphic functions in several complex variables*
- **Author(s)**: Pratiksha
- **Copyright**: Copyright © 2026 Pratiksha (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24209 (`arXiv:2606.24209v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the definitions, preliminary lemmas, main theorems, remarks, and sharpness examples of Pratiksha's preprint `arXiv:2606.24209v1` on $\varphi$-normal holomorphic functions and normal families involving total differential operators in $\mathbb{C}^n$.

All theorems, lemmas, examples, and counterexamples in `Papers.arxiv_2606_24209` are proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or unproved assumptions. All declarations live strictly inside `namespace Papers.arxiv_2606_24209` and use the canonical complex-analytic carriers `EuclideanSpace ℂ (Fin n)`, `OnePoint ℂ`, `DifferentiableOn`, `Complex.meromorphicSphericalDeriv`, `Complex.sphericalDeriv`, `Complex.radialDeriv`, `Complex.IsTranscendentalEntireOn`, and `Complex.IsNormalFamilyOn`.

## Formalization Notes

Three minor literal-statement gaps in `Pratiksha_paper_1.tex` (`arXiv:2606.24209v1`) are resolved with compiling counterexamples and sharp positive theorems (no claims or downstream results are omitted):

1. **Missing monotonicity requirement in Definition 1.2, affecting Lemma 2.1, Theorem 1.3, and Theorem 1.4** (`Pratiksha_paper_1.tex:215-227`, `:240-270`, `:359-363`, `:420-422`):
   - Definition 1.2 states the smoothly increasing condition on $\varphi : [0, 1) \to (0, \infty)$ using only $\varphi(r)(1 - r) \to \infty$ as $r \to 1^-$ and uniform ratio convergence $\mathcal{R}_a(w) \to 1$, without explicitly requiring $\varphi$ to be nondecreasing on $[0, 1)$, even though Equation (3.3) (`Pratiksha_paper_1.tex:421`) uses $\varphi(0) \le \varphi(\|a_t\|)$.
   - Without monotonicity, the literal statements fail: `Papers.arxiv_2606_24209.counterexample_unmonotone_phi_normal` constructs $n = 1$, $k = 1$, $f(z) = 4 z_1$ on $\mathbb{B} \subset \mathbb{C}^1$, $E_2 = \{2, 3\} \subset E_3 = \{2, 3, \tfrac{7}{2}\}$, and $\varphi(r) = 1$ at $r = 0$, $r$ on $(0, \tfrac{1}{2})$, $(1 - r)^{-2}$ on $[\tfrac{1}{2}, 1)$, satisfying `IsSmoothlyIncreasingLiteral`, rescaled normality, and all derivative bounds of Theorems 1.3 and 1.4 (with nonempty preimages of $0$ and $E_2$), while $f$ is not $\varphi$-normal.
   - Adding `MonotoneOn φ (Set.Ico 0 1)` (`Papers.arxiv_2606_24209.IsSmoothlyIncreasing`) restores Lemma 2.1 (`Papers.arxiv_2606_24209.phiNormal_iff_rescaled_normal`), Theorem 1.3 (`Papers.arxiv_2606_24209.phiNormal_of_three_values`), and Theorem 1.4 (`Papers.arxiv_2606_24209.phiNormal_of_two_values`).

2. **Insufficient local non-vanishing hypothesis for higher orders $k \ge 2$ in Theorem 1.7 and Theorem 1.9** (`Pratiksha_paper_1.tex:285-287`, `:302-304`, `:501-536`):
   - Theorems 1.7 and 1.9 assume non-vanishing only on a sub-ball $\Delta(0, \delta) \subset U$ ($\delta \in (0, 1)$) for arbitrary order $k \ge 1$ and arbitrary monomial $M_{D_*}[f]$. For every $k \ge 2$, this fails even on the one-dimensional unit disk $U = \mathbb{D} \subset \mathbb{C}^1$, because rescaling centers may accumulate outside $\Delta(0, \delta)$ and produce non-zero-free linear limits $h$.
   - `Papers.arxiv_2606_24209.counterexample_totalDiffMonomial_local_zeroFree_higher_order` refutes both theorems for every $k \ge 2$ using $F_t(z) = (t + 1)(z - \tfrac{1}{2})(2^{k-1} - \tfrac{1}{2} - z)$ on $\Delta(0, 1) \subset \mathbb{C}^1$, which is non-vanishing on $\Delta(0, \tfrac{1}{4})$, vanishes at $\tfrac{1}{2}$, satisfies $|D_*^k F_t(z)| \le 2^{k+1}|F_t(z)|$, and is not normal on $\Delta(0, 1)$.

3. **Missing radial/star-convex domain hypothesis for $n \ge 2$ in Theorem 1.7 and Theorem 1.9** (`Pratiksha_paper_1.tex:285-287`, `:302-304`, `:501-503`):
   - Theorems 1.7 and 1.9 are stated for arbitrary domains $U \subset \mathbb{C}^n$ containing $\Delta(0, \delta)$, while the proof invokes Lemma 2.4 (proved on the unit ball $\mathbb{B}$) directly on $U$. Because $D_*$ differentiates solely along radial rays from $0$, for every $n \ge 2$, every order $k$, and every monomial tuple $m$, there exist a non-star-convex open connected domain $U \subset \mathbb{C}^n$ containing $\Delta(0, \tfrac{1}{8})$ and a globally non-vanishing entire family satisfying uniform total-derivative bounds on every finite-value level set that fails to be normal on $U$ (`Papers.arxiv_2606_24209.counterexample_totalDiffMonomial_non_starConvex_domain`).
   - Sharp repairs for both Theorems 1.7 and 1.9 are formalized in `MonomialNormality.lean`: (a) on arbitrary open `StarConvex ℝ 0 U` domains in $\mathbb{C}^n$ (with specializations to `Metric.ball 0 R` and `Set.univ`), both for all $k \ge 1$ under global non-vanishing on $U$ and for $k = 1$ under local non-vanishing on `Metric.ball 0 δ`; and (b) on arbitrary open preconnected domains $U \subseteq \mathbb{C}^1$ in dimension $n = 1$.

4. **Index convention and minor source prose notes**:
   - In Examples 1.9 (`Pratiksha_paper_1.tex:310-311`) and 1.13 (`Pratiksha_paper_1.tex:344-346`), families indexed by $t \in \mathbb{N}$ use `(t : ℂ) + 1` in Lean (since Lean's `ℕ` starts at `0`, whereas the source uses $t \ge 1$). In Example 1.13 (`Pratiksha_paper_1.tex:345`), the source text writes "non-vanishing" by oversight although $f_t(1) = 0$ with $1 \in U$ (precisely demonstrating why non-vanishing is essential).

## Module Map

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2606_24209.lean](Papers/arxiv_2606_24209/) | Root export module re-exporting all eight submodules. |
| [PartialAndTotalDeriv.lean](Papers/arxiv_2606_24209/PartialAndTotalDeriv.lean) | Multi-index partial derivatives `D^J`, total derivatives `D_*^l` (Definition 1.5, via `Complex.radialDeriv`), total differential monomials `M_{D_*}[f]` (Definition 1.8), non-homogeneous total linear differential polynomials (Definition 1.10), exponential-ray identities, and Remark 1.6 (`totalDeriv_isTranscendentalEntireSCV`, `exists_transcendentalEntireSCV_partialDerivE_not_transcendental`). |
| [NevanlinnaReduction.lean](Papers/arxiv_2606_24209/NevanlinnaReduction.lean) | One-variable Nevanlinna value-distribution contradictions (`not_entire_three_values_deriv_zero`, `not_entire_two_values_deriv_double_zero`, `not_entire_monomial_values_zero`) backing the proofs of Theorems 1.3, 1.4, 1.7, and 1.9. |
| [RescalingLemmas.lean](Papers/arxiv_2606_24209/RescalingLemmas.lean) | Levi-form spherical derivative identity (`sphericalDeriv_eq_sSup_sqrt_re_leviForm`), Definition 1.2 (`IsSmoothlyIncreasingLiteral`, `IsSmoothlyIncreasing`, `IsPhiNormal`), Lemma 2.1 (`phiNormal_iff_rescaled_normal`), Lemma 2.2 (`zalcman_pang_ball`), Lemma 2.3 (`hurwitz_domain`, `hurwitz_eventually_exists_eq_domain`), and simply-connected holomorphic $m$-th root extraction. |
| [LiuCaoZalcman.lean](Papers/arxiv_2606_24209/LiuCaoZalcman.lean) | Lemma 2.4 (`liu_cao_zalcman_ball` for $-1 < k < 1$, `liu_cao_zalcman_ball_zeroFree` for $-1 < k$, and the star-convex domain generalization `liu_cao_zalcman_starConvex`). |
| [PhiNormality.lean](Papers/arxiv_2606_24209/PhiNormality.lean) | Definition 1.1 (`IsNormalOnDisk` on `ℂ → OnePoint ℂ`, `isNormalOnDisk_coe_iff`, `isNormalOnDisk_recip`), Theorem 1.3 (`phiNormal_of_three_values`), Theorem 1.4 (`phiNormal_of_two_values`), unmonotone-weight counterexample (`counterexample_unmonotone_phi_normal`), and joint intended-domain witnesses (`exists_intended_domain_phiNormal_two_values`, `exists_intended_domain_phiNormal_three_values`). |
| [MonomialNormality.lean](Papers/arxiv_2606_24209/MonomialNormality.lean) | Sharp star-convex (`ℂⁿ`), ball, entire-space, and unrestricted-domain (`ℂ¹`) formalizations of Theorem 1.9 (`totalDiffMonomial_normal_*`) and Theorem 1.7 (`iterTotalDeriv_normal_*`, `totalDeriv_normal_*`), plus joint witness (`exists_intended_domain_totalDiffMonomial_normal`). |
| [MonomialExamples.lean](Papers/arxiv_2606_24209/MonomialExamples.lean) | Higher-order local non-vanishing counterexample (`counterexample_totalDiffMonomial_local_zeroFree_higher_order`), non-star-convex domain counterexample (`counterexample_totalDiffMonomial_non_starConvex_domain`), and Example 1.9 (`example_totalDiffMonomial_zeroFree_essential`). |
| [LinearDiffNormality.lean](Papers/arxiv_2606_24209/LinearDiffNormality.lean) | Theorem 1.11 (`manket_nevo_normal`), Theorem 1.13 (`totalLinearDiffPoly_normal_ball` via Lemma 2.4 and unrestricted-domain `totalLinearDiffPoly_normal` for arbitrary open preconnected $U \subseteq \mathbb{C}^n$), Example 1.13 (`example_totalLinearDiffPoly_zeroFree_essential`), and joint witness (`exists_intended_domain_totalLinearDiffPoly_normal`). |

## Paper-to-Lean Index

| Paper Item (`Pratiksha_paper_1.tex`) | Lean Declaration (`namespace Papers.arxiv_2606_24209`) |
| :--- | :--- |
| Definition 1.1 (Equation (1.1)) | `IsNormalOnDisk` |
| Equation (1.3) | `sphericalDeriv_eq_sSup_sqrt_re_leviForm` |
| Definition 1.2 (Equations (1.5)–(1.7)) | `IsSmoothlyIncreasingLiteral`, `IsSmoothlyIncreasing`, `IsPhiNormal` |
| Equation (1.8) | `multiPartialDeriv` |
| Theorem 1.3 | `phiNormal_of_three_values` |
| Theorem 1.4 | `phiNormal_of_two_values` |
| Definition 1.5 | `totalDeriv`, `iterTotalDeriv` |
| Remark 1.6 | `totalDeriv_isTranscendentalEntireSCV`, `exists_transcendentalEntireSCV_partialDerivE_not_transcendental` |
| Theorem 1.7 | `iterTotalDeriv_normal_of_zeroFree_starConvex`, `totalDeriv_normal_starConvex`, `iterTotalDeriv_normal_of_zeroFree_dimOne`, `totalDeriv_normal_dimOne`, `iterTotalDeriv_normal_of_zeroFree_ball`, `iterTotalDeriv_normal_of_zeroFree_univ`, `totalDeriv_normal_ball`, `totalDeriv_normal_univ` (plus counterexamples `counterexample_totalDiffMonomial_local_zeroFree_higher_order`, `counterexample_totalDiffMonomial_non_starConvex_domain`) |
| Definition 1.8 (Equation (1.12)) | `totalDiffMonomial`, `totalDiffMonomialDeg`, `totalDiffMonomialWeight` |
| Theorem 1.9 | `totalDiffMonomial_normal_of_zeroFree_starConvex`, `totalDiffMonomial_normal_order_one_starConvex`, `totalDiffMonomial_normal_of_zeroFree_dimOne`, `totalDiffMonomial_normal_order_one_dimOne`, `totalDiffMonomial_normal_of_zeroFree_ball`, `totalDiffMonomial_normal_of_zeroFree_univ`, `totalDiffMonomial_normal_order_one_ball`, `totalDiffMonomial_normal_order_one_univ` (plus counterexamples in `MonomialExamples.lean`) |
| Example 1.9 | `example_totalDiffMonomial_zeroFree_essential` |
| Definition 1.10 (Equation (1.13)) | `totalLinearDiffPoly`, `totalLinearDiffPolyGen` |
| Theorem 1.11 | `manket_nevo_normal` |
| Question 1.12 | Answered positively by `totalLinearDiffPoly_normal_ball`, `totalLinearDiffPoly_normal` |
| Theorem 1.13 | `totalLinearDiffPoly_normal_ball`, `totalLinearDiffPoly_normal` |
| Example 1.13 | `example_totalLinearDiffPoly_zeroFree_essential` |
| Lemma 2.1 | `phiNormal_iff_rescaled_normal` |
| Lemma 2.2 | `zalcman_pang_ball` |
| Lemma 2.3 | `hurwitz_domain`, `hurwitz_eventually_exists_eq_domain` |
| Lemma 2.4 | `liu_cao_zalcman_ball`, `liu_cao_zalcman_ball_zeroFree`, `liu_cao_zalcman_starConvex` |
