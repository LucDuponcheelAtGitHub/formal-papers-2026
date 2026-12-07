# On a Non-Prox-Regularity Example by Rockafellar and Wets (`arXiv:2609.23279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Isaac Jasper and Xianfu Wang, *On a Non-Prox-Regularity Example by Rockafellar and Wets* (`arXiv:2609.23279`, 2026). All definitions, intermediate lemmas, theorems, corollaries, and examples are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

Reference source: `main.tex` (`arXiv:2609.23279`, *On a Non-Prox-Regularity Example by Rockafellar and Wets*, by Isaac Jasper and Xianfu Wang).

### 1. Continuity at `0` in Section 4, Theorem 4.1

- **Compiled location**: Section 4, Theorem 4.1, lines 561–630 of `main.tex` (`arXiv:2609.23279`).
- **Note**: Theorem 4.1 assumes on `f : ℝ → ℝ` only that:
  1. `f(0) = 0`,
  2. there exists `C > 0` such that `f(x) ≥ C |x|` for every `x ∈ ℝ`, and
  3. `f'(x)` exists on `(0, a)` for some `a > 0` with `\limsup_{x \to 0^+} f'(x) = +\infty` and `\liminf_{x \to 0^+} f'(x) = -\infty`.

  In the proofs of items `(b)` and `(c)` (lines 611 and 618), the Darboux sequence `x^\nu → 0^+` is used to witness `x^\nu \xrightarrow[f]{} 0` (requiring `f(x^\nu) → f(0) = 0`) and to choose `\nu` large enough that `f(x^\nu) < \varepsilon`. Without continuity of `f` at `0`, neither step holds, and conclusion `(c)` (that `f` is not prox-regular at `x = 0` for `0 ∈ \partial f(0)`) is false.

- **Counterexample**: Define `g : ℝ → ℝ` (`Papers.arxiv_2609_23279.discontinuousOscillatingFun` in `Papers/arxiv_2609_23279/Counterexample.lean`) by
  $$g(x) = \begin{cases} 2|x| + 1 + x \sin(1 / x^2), & x \ne 0, \\ 0, & x = 0. \end{cases}$$
  Then `g(0) = 0`, `g(x) ≥ |x|` for all `x ∈ ℝ` (so `(ii)` holds with `C = 1`), and for `x ∈ (0, 1)` we have `g'(x) = 2 + \sin(1/x^2) - (2/x^2)\cos(1/x^2)`, which oscillates between `-\infty` and `+\infty` as `x → 0^+`. However, `g(x) ≥ 1` for every `x ≠ 0`, so the `g`-attentive localization `{x ∈ ℝ | |x| ≤ 1/2, g(x) ≤ g(0) + 1/2}` collapses to `{0}`, and `g` is prox-regular at `0` for `0` (with `\varepsilon = 1/2` and `\rho = 0`). This is formally verified in `Papers.arxiv_2609_23279.discontinuousOscillatingFun_isProxRegularAtFor`.

- **Formalization**: Adding minimal right-continuity `ContinuousWithinAt f (Set.Ioi 0) 0` (which holds automatically for the explicit family `f_{m,n}` in Example 4.2, `jasperWangFun`) restores the `f`-attentive convergence `f(x^\nu) → f(0)` and yields the exact conclusions of Theorem 4.1 (`innerLimitingSubdiff_zero_eq_univ` and `not_isProxRegularAtFor_zero_zero` in `Papers/arxiv_2609_23279/Counterexample.lean`).

## Source & Attribution

- **Title**: *On a Non-Prox-Regularity Example by Rockafellar and Wets*
- **Author(s)**: Isaac Jasper, Xianfu Wang
- **Copyright**: Copyright © 2026 Isaac Jasper, Xianfu Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23279 (`arXiv:2609.23279v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2609_23279/Basic.lean` (Section 2):
  - Set-valued monotonicity (`IsMonotoneSetValued`), local boundedness (`IsLocallyBoundedSetValued`), sequential outer and inner limits (`setValuedLimsup`, `setValuedLiminf`), outer/inner semicontinuity and continuity (`Dynamics.IsOuterSemicontinuousAt`, `IsInnerSemicontinuousAt`, `IsContinuousSetValuedAt`), closed-graph equivalence (`forall_isOuterSemicontinuousAt_iff_isClosed_graph`), and set-valued Lipschitz continuity (`IsLipschitzSetValuedOn`).
  - Prox-boundedness and its threshold (`IsProxBounded`, `proxBoundedThreshold`, Definition 2.5) and general properties of `TauCeti.moreauYosida` and `TauCeti.moreauYosidaResolvent` for proper, lower semicontinuous, prox-bounded extended-real functions on metric spaces (Facts 2.6, 2.8, 2.12: `moreauYosida_ne_bot_of_lt_proxBoundedThreshold`, `moreauYosida_ne_top_of_isProperPotential`, `moreauYosidaResolvent_nonempty_of_isProxBounded`, `isCompact_moreauYosidaResolvent_of_isProxBounded`, `continuousOn_toReal_moreauYosida`, `tendsto_moreauYosida_nhdsGT_zero`, `isMonotoneSetValued_moreauYosidaResolvent`, `isOuterSemicontinuousAt_moreauYosidaResolvent_of_lowerSemicontinuous`, `isLocallyBoundedSetValued_moreauYosidaResolvent_of_isProxBounded`, plus 1D real-function specializations).
  - Single-valuedness of regular subdifferentials at points of differentiability (Fact 2.3: `innerFrechetSubdiff_eq_singleton_of_hasFDerivAt`, `hasDerivAt_innerFrechetSubdiff_coe_eq_singleton`) and Baire-category proof that monotone set-valued mappings that are Lipschitz continuous on an open ball in `ℝⁿ` are single-valued there (`exists_unique_mem_of_isMonotone_of_isLipschitzOn`), together with single-valuedness and single-valued Lipschitz continuity (`LipschitzOnWith` for `VariationalAnalysis.proximalOp φ τ`) of `TauCeti.moreauYosidaResolvent φ τ` on any open set `U` (Corollary 2.15: `exists_unique_mem_moreauYosidaResolvent_of_isLipschitzOn`).
- `Papers/arxiv_2609_23279/RockafellarWetsExample.lean` (Equation `(1)` and Section 3):
  - General graph-partition discontinuity and multivaluedness criterion (`exists_mem_segment_not_isContinuousSetValuedAt`, `exists_not_isContinuousSetValuedAt_of_graph_partition`) for outer semicontinuous, locally bounded set-valued mappings with convex domains.
  - Analysis of `rockafellarWetsFun` (`f(x) = |x|(1 + sin(1/x))` for `x ≠ 0`, `f(0) = 0`) along the sequences `ellSeq n = 2 / (π(4n + 3))` and `mSeq n = 2 / (π(4n + 1))` (`rockafellarWetsFun_ellSeq`, `rockafellarWetsFun_mSeq`, `moreauYosidaResolvent_rockafellarWetsFun_ellSeq`, `strictAnti_ellSeq`, `ellSeq_lt_mSeq_lt_ellSeq_sub_one`, `floor_sub_three_mul_pi_div_eq_of_mem_Ioo`).
  - Range-gap existence (`exists_notMem_range_moreauYosidaResolvent_mSeq`) and proof that for every `τ > 0`, `TauCeti.moreauYosidaResolvent` of `rockafellarWetsFun` is discontinuous (failing inner semicontinuity), multivalued, and not locally Lipschitz in every neighborhood of `0` (`exists_not_isContinuousSetValuedAt_moreauYosidaResolvent_rockafellarWetsFun`, `not_isLipschitzSetValuedOn_moreauYosidaResolvent_rockafellarWetsFun`).
- `Papers/arxiv_2609_23279/Counterexample.lean` (Section 4):
  - Sufficient criteria for a function `f : ℝ → ℝ` with `f 0 = 0`, `C |x| ≤ f x` (`C > 0`), `ContinuousWithinAt f (Set.Ioi 0) 0`, and `deriv f` oscillating between `-∞` and `+∞` as `x → 0⁺` to have a locally Lipschitz proximal mapping (`moreauYosidaResolvent_eq_singleton_zero_of_abs_lt`, `moreauYosida_eq_of_abs_lt`, `isLipschitzSetValuedOn_moreauYosidaResolvent_ball`, `hasDerivAt_toReal_moreauYosida_of_abs_lt`) and full limiting subdifferential `∂ f(0) = ℝ` (`Icc_subset_innerFrechetSubdiff_zero`, `innerLimitingSubdiff_zero_eq_univ`), while failing prox-regularity at `0` for `0` (`not_isProxRegularAtFor_zero_zero`).
  - Verification of the corrected explicit family `jasperWangFun m n x = |x|(m + sin(1/(n x)))` (`m > 1`, `n ≠ 0`, `jasperWangFun_example`), together with the counterexample `discontinuousOscillatingFun` showing that right-continuity at `0` cannot be omitted in Theorem 4.1 (`discontinuousOscillatingFun_isProxRegularAtFor`).

## Scope & Notes

- All results are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 4.1 in `arXiv:2609.23279` implicitly uses right-continuity of `f` at `0` (`f(x^\nu) → f(0)` as `x^\nu → 0⁺`) when passing to the limit along Darboux sequences; see `## Formalization Notes` for details, a compiling counterexample without continuity at `0`, and the repaired formal statement.
