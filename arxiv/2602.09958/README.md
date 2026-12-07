# l'Hôpital Rules for Complex-Valued Functions in Higher Dimensions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Albert Chern and Sadashige Ishida, *l'Hôpital rules for complex-valued functions in higher dimensions* (`arXiv:2602.09958v1`), built directly on Mathlib and TauCeti under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below document two minor statement discrepancies observed when formalizing the compiled LaTeX source `LHopitalRuleArxivFeb2026.tex` (`arXiv:2602.09958v1`, dated 2026-02-10). Both are easily resolved by adding the natural local or domain restriction, and both counterexamples and amended statements are formally verified in Lean 4 under standard Lean axioms.

### 1. Global-interval smoothness conclusion in Theorem 3 (`thm:PathDependentlHopital`)

- **Source location**: `arXiv:2602.09958v1`, `LHopitalRuleArxivFeb2026.tex`, lines 242–250 (Section 3, Theorem 3) and lines 503–508 (Appendix D, Proof of Theorem 3).
- **Note**: Theorem 3 assumes that the smooth curve $\gamma : (-\varepsilon, \varepsilon) \to \Omega$ satisfies $\gamma(0) \in \Gamma$ and is transverse to $\Gamma$ at $t = 0$ ($g_\gamma' = Dg|_{\gamma(0)} \gamma'(0) \neq 0$). The directional limit formula
  $$\lim_{t \to 0} \frac{f(\gamma(t))}{g(\gamma(t))} = \frac{1}{g_\gamma'} \left(\frac{Df}{Dg}\right)_{\gamma(0)} g_\gamma'$$
  holds as stated. However, the final sentence asserts that there exists a smooth nowhere-vanishing function $\varphi \in C^\infty((-\varepsilon, \varepsilon); \mathbb{C})$ on the *entire* given interval $(-\varepsilon, \varepsilon)$ satisfying $f(\gamma(t)) = g(\gamma(t))\varphi(t)$, and Appendix D invokes Lemma 4 (`lem:ComplexQuotient1D`) on $(-\varepsilon, \varepsilon)$. Because transversality is assumed only at $t = 0$, the path $\gamma$ may re-enter $\Gamma$ non-transversely at another time $t_1 \in (-\varepsilon, \varepsilon) \setminus \{0\}$, where the quotient can fail to extend even continuously.
- **Counterexample**: In `Papers/arxiv_2602_09958/PathDependent.lean` (`Papers.arxiv_2602_09958.path_dependent_lhopital_global_counterexample`), take $\Omega = \mathbb{R}^2$, $f(x, y) = x - i y$, $g(x, y) = x + i y$ (smooth with common simple zero set $\Gamma = \{(0, 0)\}$), $\varepsilon = 2$, and the smooth path
  $$\gamma(t) = \bigl(t \cdot \psi(1 - t),\; \psi(t - 1)\bigr),$$
  where $\psi(s) = e^{-1/s}$ for $s > 0$ and $\psi(s) = 0$ for $s \le 0$ (`expNegInvGlue`). Then $\gamma \in C^\infty((-2, 2); \mathbb{R}^2)$, $\gamma(0) = (0, 0)$, and $Dg|_{\gamma(0)} \gamma'(0) = e^{-1} \neq 0$. Yet $f(\gamma(t)) / g(\gamma(t)) = 1$ for $t \in (0, 1)$ and $-1$ for $t \in (1, 2)$, so no continuous function $\varphi$ on $(-2, 2)$ satisfies $f(\gamma(t)) = g(\gamma(t))\varphi(t)$.
- **Amended statements**:
  1. *Local regularity* (`Papers.arxiv_2602_09958.path_dependent_lhopital_local_contDiff` and `path_dependent_lhopital_local_smooth`): under the original hypotheses, there exists $0 < \delta \le \varepsilon$ and a nowhere-vanishing $\varphi \in C^{k-1}((-\delta, \delta); \mathbb{C})$ ($C^\infty$ when $k = \infty$) satisfying $f(\gamma(t)) = g(\gamma(t))\varphi(t)$ on $(-\delta, \delta)$ with $\varphi(0) = (g_\gamma')^{-1} (Df/Dg)_{\gamma(0)} g_\gamma'$.
  2. *Global regularity* (`Papers.arxiv_2602_09958.path_dependent_lhopital_global_contDiff` and `path_dependent_lhopital_global_smooth`): assuming additionally that $Dg|_{\gamma(t)}\gamma'(t) \neq 0$ for every $t \in (-\varepsilon, \varepsilon)$ with $\gamma(t) \in \Gamma$, a nowhere-vanishing $\varphi \in C^{k-1}((-\varepsilon, \varepsilon); \mathbb{C})$ exists on the full interval $(-\varepsilon, \varepsilon)$.

### 2. Domain $\Omega = \mathbb{R}^2$ in Remark 1 referencing Example 3 (`eg:c0_quotient`)

- **Source location**: `arXiv:2602.09958v1`, `LHopitalRuleArxivFeb2026.tex`, lines 208–215 (Section 2, Example 3) and lines 302–304 (Section 4, Remark 1).
- **Note**: Example 3 defines $f(x, y) = x + x^2 + i x + i y$ and $g(x, y) = x + i x + i y$ on $\Omega = \mathbb{R}^2$. As Example 3 states, $\varphi(x, y) = 1 + x^2 / (x + i(x + y))$ (with $\varphi(0, 0) = 1$) defines a continuous quotient on all of $\mathbb{R}^2$ that is not differentiable at $(0, 0)$. Remark 1 then states that Theorem 4 (`thm:ComplexQuotientnD`) applies to this pair because $(Df/Dg)_{(0,0)} = I_2$. However, on $\Omega = \mathbb{R}^2$, the functions do not share a common zero set: $f(-1, 1) = (-1 + 1) + i(-1 + 1) = 0$ whereas $g(-1, 1) = -1 \neq 0$, and accordingly $\varphi(-1, 1) = 0$ (so no non-vanishing quotient exists on $\mathbb{R}^2$).
- **Counterexample**: Verified in `Papers/arxiv_2602_09958/Examples.lean` (`Papers.arxiv_2602_09958.ex3_extra_zero_on_univ`), proving `ex3F !₂[-1, 1] = 0`, `ex3G !₂[-1, 1] = -1 ≠ 0`, `zeroSet ex3F Set.univ ≠ zeroSet ex3G Set.univ`, `ex3Quotient !₂[-1, 1] = 0`, and that no nowhere-vanishing function `φ` on `ℝ²` satisfies `ex3F = ex3G * φ`.
- **Formalized statement**: Verified in `Papers/arxiv_2602_09958/Examples.lean` (`Papers.arxiv_2602_09958.ex3_remark_on_unit_ball` and `ex3_no_differentiable_quotient_on_unit_ball`), restricting $\Omega$ to the open unit disk $B(0, 1) \subset \mathbb{R}^2$ (or any open neighborhood of $(0, 0)$ omitting $(-1, 1)$), where $f, g \in C^\infty(B(0, 1); \mathbb{C})$ share the common simple zero set $\{(0, 0)\}$, satisfy $(Df/Dg)_{(0,0)} = I_2$, fulfill all hypotheses of Theorem 4, and admit a unique continuous non-vanishing quotient on $B(0, 1)$ that is not differentiable at $(0, 0)$.

## Source & Attribution

- **Title**: *l'Hôpital rules for complex-valued functions in higher dimensions*
- **Author(s)**: Albert Chern, Sadashige Ishida
- **Copyright**: Copyright © 2026 Albert Chern, Sadashige Ishida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.09958 (`arXiv:2602.09958v1`); arXiv math.CV (2026-02-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, examples, remarks, and Section 5 generalizations ($C^k \to C^{k-1}$ regularity for $1 \le k \le \infty$ and arbitrary boundaryless smooth real Banach manifolds) from `LHopitalRuleArxivFeb2026.tex` are formalized inside `namespace Papers.arxiv_2602_09958` and proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Two minor statement discrepancies in the compiled preprint—concerning global-interval regularity in Theorem 3 (`thm:PathDependentlHopital`) and the global domain $\Omega = \mathbb{R}^2$ in Remark 1 referencing Example 3 (`eg:c0_quotient`)—are documented with compiling Lean counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1, Theorem 1 (`thm:RealQuotient1D`), Appendix B | `Papers/arxiv_2602_09958/RealQuotient.lean` | `real_quotient_oneD_contDiff`, `real_quotient_oneD_smooth` |
| Section 1, Theorem 2 (`thm:RealQuotientnD`), Appendix C | `Papers/arxiv_2602_09958/RealQuotient.lean` | `whitney_slice_factorization`, `real_quotient_nD_contDiff`, `real_quotient_nD_smooth` |
| Section 2, Definition 1 (Simple zero) | `Papers/arxiv_2602_09958/Defs.lean` | `HasRealSimpleZeros`, `HasComplexSimpleZeros`, `hasComplexSimpleZeros_iff_finrank_range_eq_two` |
| Section 2, Examples 1–3 (`eg:NonexampleRatio1`, `eg:NonexampleRatio2`, `eg:c0_quotient`) | `Papers/arxiv_2602_09958/Examples.lean` | `ex1_properties`, `ex1_no_continuous_quotient`, `ex2_properties`, `ex2_no_continuous_quotient`, `ex3Quotient_continuous`, `ex3Quotient_not_differentiableAt_zero` |
| Section 3, Definition 2 (`eq:DefinitionOfA`, `eq:RatioOfDerivatives`) | `Papers/arxiv_2602_09958/Defs.lean` | `ker_fderiv_eq_of_common_zeroSet`, `existsUnique_derivRatio`, `derivRatio`, `derivRatioMatrix`, `derivRatio_comp_diffeo` |
| Section 3, Theorem 3 (`thm:PathDependentlHopital`), Appendix D (`lem:ComplexQuotient1D`) | `Papers/arxiv_2602_09958/PathDependent.lean` | `complex_quotient_oneD_contDiff`, `path_dependent_lhopital_limit_matrix`, `path_dependent_lhopital_local_contDiff`, `path_dependent_lhopital_global_contDiff`, `path_dependent_lhopital_global_counterexample` |
| Section 4, Definition 3 (`def:ConformalEquivalence`, `eq:ScaledRotation`) | `Papers/arxiv_2602_09958/ScaledRotation.lean`, `Papers/arxiv_2602_09958/Defs.lean` | `scaledRotationMatrix`, `IsScaledRotation`, `isScaledRotation_iff_polar`, `isScaledRotation_and_ne_zero_iff_transpose_mul_self_and_det_pos`, `ComplexLinearlyRelated`, `complexLinearlyRelated_iff_exists_mul` |
| Section 4, Theorem 4 (`thm:ComplexQuotientnD`), Corollary 1 (`cor:ComplexLinearEquivalenceRelation`), Appendix E (`cl:P and Q`) | `Papers/arxiv_2602_09958/ComplexQuotient.lean` | `claim_factor_clm`, `claim_P_and_Q_matrix`, `complex_quotient_nD_iff`, `complex_quotient_nD_euclidean_iff`, `derivRatio_path_independent_of_complexLinearlyRelated`, `complexLinearlyRelated_equivalence_c1`, `complexLinearlyRelated_equivalence_smooth` |
| Section 4, Remark 1 & Section 4.1 (Open problem examples) | `Papers/arxiv_2602_09958/Examples.lean` | `ex3_extra_zero_on_univ`, `ex3_remark_on_unit_ball`, `openProbA_properties`, `openProbB_properties`, `witness3D_theorem4` |
| Section 5 (`sec:Generalizations`, smooth manifolds & `C^k` regularity) | `Papers/arxiv_2602_09958/Manifolds.lean` | `real_quotient_manifold_contDiff`, `path_dependent_lhopital_manifold_limit`, `path_dependent_lhopital_manifold_local_contDiff`, `complex_quotient_manifold_iff`, `complexLinearlyRelatedM_equivalence_c1` |
| Appendix A (`lemma:Whitney`, `lemma:Taylor`) & Appendix D (`lemma:ComplexWhitney`) | `Papers/arxiv_2602_09958/TaylorFactorization.lean` | `whitney_oneD_factorization`, `complex_whitney_oneD_factorization`, `taylor_firstOrder_factorization`, `taylor_firstOrder_matrix_factorization` |
| Appendix E, Example 4 (`eg:infinite_bump_functions`) | `Papers/arxiv_2602_09958/InfiniteBumps.lean` | `bumpFn`, `infiniteBumpSum`, `contDiffAt_infiniteBumpSum_ne_zero`, `tendsto_infiniteBumpSum_comp_transverse`, `not_tendsto_infiniteBumpSum_parabolicCurve`, `not_continuousAt_infiniteBumpSum_zero` |

## Building

```bash
lake build
```
