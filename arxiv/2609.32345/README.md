# Equilibrium Joining Strategies for Queues in Two-Phase Random Environment (`arXiv:2609.32345v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Konstantin Avrachenkov and Uri Yechiali, *Equilibrium Joining Strategies for
Queues in Two-Phase Random Environment*, `arXiv:2609.32345v1`
(`StrategicEnvConfarxiv.tex`), accepted at ASMTA 2026.

**Umbrella**: `Papers.arxiv_2609_32345` ([`Papers/arxiv_2609_32345.lean`](Papers/arxiv_2609_32345/)).

## Formalization Notes

Paper: Konstantin Avrachenkov and Uri Yechiali, *Equilibrium Joining Strategies for Queues in
Two-Phase Random Environment*, `arXiv:2609.32345v1`
(`StrategicEnvConfarxiv.tex`).

None.

## Source & Attribution

- **Title**: *Equilibrium Joining Strategies for Queues in Two-Phase Random Environment*
- **Author(s)**: Konstantin Avrachenkov, Uri Yechiali
- **Copyright**: Copyright © 2026 Konstantin Avrachenkov, Uri Yechiali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32345 (`arXiv:2609.32345v1`); arXiv math.PR (2026), accepted at ASMTA 2026 (Springer LNCS)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, singular-perturbation limits, equilibrium characterizations,
and numerical-example identities in `StrategicEnvConfarxiv.tex` are
formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero custom axioms. All declarations live strictly inside `namespace
Papers.arxiv_2609_32345`. (The plotted curve `EOJoinProb.png` in Section 6 is referenced in the
TeX source without a figure file in the archive; all analytic equations and parameter values of
Section 6 are formalized.)

## Module Architecture

| Module | Lines | Scope (`StrategicEnvConfarxiv.tex`) |
|:--- | ---: |:--- |
| [`DeviationMatrix.lean`](Papers/arxiv_2609_32345/DeviationMatrix.lean) | 587 | Section 2 (`\label{prop:Qclosed}` proof): Kemeny–Snell fundamental matrix $Z = (I - P + \mathbf{1}\pi)^{-1}$, deviation matrix $H = (I - \mathbf{1}\pi)(I - P + \mathbf{1}\pi)^{-1}$, group-inverse identification, finite-horizon power sums $\sum_{k=0}^n P^k$, irreducible row-stochastic specialization, and explicit `Fin 2` closed forms. |
| [`QueueDynamics.lean`](Papers/arxiv_2609_32345/QueueDynamics.lean) | 1297 | Sections 1, 3, 3.1–3.2, 4, 5: two-phase CTMC environment generator and stationary marginals `twoPhaseEnvMarginal`, countable-state global balance `IsTwoPhaseQueueStationary`, level-cut and phase-switch flux identities, Palm distributions `twoPhasePalmDist` and `twoPhasePalmPosterior`, finite-buffer generator `twoPhaseFinBufferGen`, and rapid/slow singular-perturbation limits. |
| [`QbdMatrixGeometric.lean`](Papers/arxiv_2609_32345/QbdMatrixGeometric.lean) | 1394 | Sections 4.1–4.2, 5.1–5.2, 6: `2 × 2` QBD rate blocks, Neuts's minimal nonnegative rate matrix `qbdRateMatrix` ($\mathcal{R}$), matrix-geometric stationary distribution `qbdStationaryDist` ($p_n = p_0 \mathcal{R}^n$), and pointwise convergence in rapid-oscillation and slow-transition limits. |
| [`FullyObservable.lean`](Papers/arxiv_2609_32345/FullyObservable.lean) | 1007 | Section 2 (FO case, `\label{eq:sys4si}`–`\label{eq:ind_strategy}`) and Section 3 (`\label{eq:s0diff}`–`\label{eq:sojourn-phase-order}`): initial expected service times $s_i(0)$, completion matrix $Q$, sojourn recurrence $s(n)$, Kemeny–Snell closed form, level and phase monotonicity, equilibrium balking thresholds $\bar{n}_i$, and perturbation limits. |
| [`QueueObservable.lean`](Papers/arxiv_2609_32345/QueueObservable.lean) | 814 | Section 3 (QO case, `\label{eq:P0_in}`–`\label{prop:QO-monotonicity}`, Subsections 3.1–3.2): Palm-conditioned joining utility $U_{L=n}$, strict utility decrease and threshold equilibrium structure under the monotone likelihood ratio (MLR) order, rapid-oscillation Naor reduction, and slow-transition primitive MLR condition $(\mu_1 - \mu_2)(\rho_1 - \rho_2) \le 0$ and threshold equilibrium inequalities. |
| [`EnvironmentObservable.lean`](Papers/arxiv_2609_32345/EnvironmentObservable.lean) | 950 | Section 4 (EO case, `\label{sec:EOcase}`–`\label{eq:slow_limit}`, Subsections 4.1–4.2) and Section 6: conditional PASTA utility equivalence, variational best-response equilibrium characterization, three-case rapid-oscillation classification, unique slow-transition equilibrium `eoSlowEquilibrium`, and Section 6 numerical example identities ($p_{1\bullet} = 4/7$, $p_{2\bullet} = 3/7$, slow limit $[1/2, 2/3]$, fast locus $8a_1^* + 9a_2^* = 10$). |
| [`Unobservable.lean`](Papers/arxiv_2609_32345/Unobservable.lean) | 1272 | Section 5 (NO case, `\label{eq:ExpUtilNO}`–`\label{eq:astarNO}`, Subsections 5.1–5.2): Palm-weighted expected utility, best-response equilibrium conditions, three-case rapid-oscillation classification, strict monotonicity and vertical asymptote at $1/\rho_2$ in the slow-transition limit, explicit quadratic discriminant $D$ and interior root `noSlowInteriorRoot`, and three-case slow-transition equilibrium classification. |

## Upstream Reuse

Canonical carriers and foundational results are imported directly from `Mathlib` and `PaperLib`:
- `Matrix`, `Matrix.vecMulVec`, `Matrix.diagonal`, `Matrix.rowStochastic`, `Matrix.IsIrreducible`,
  `Filter.Tendsto`, `tendsto_tsum_of_dominated_convergence`, `HasSum`, `Summable`, `sInf` (`Mathlib`).
- `Matrix.IsDrazinInverseOf`, `Matrix.drazinInverse`, `Matrix.IsGroupInverseOf`,
  `Matrix.groupInverse` (`PaperLib.RingTheory.GeneralizedInverse.Drazin`,
  `PaperLib.LinearAlgebra.Matrix.GroupInverse`).
- `IsStochasticMatrix`, `Matrix.existsUnique_stationaryVec_of_isIrreducible_rowStochastic`,
  `Matrix.stationaryVec_eq_inv_sum_smul_of_vecMul_eq`
  (`PaperLib.LinearAlgebra.Matrix.Substochastic`).
- `Matrix.IsMarkovGenerator`, `Matrix.uniformizedChain`,
  `Matrix.isStochasticMatrix_uniformizedChain`, `Matrix.isStationaryMeasure_uniformizedChain_iff`
  (`PaperLib.Probability.MarkovProcess.MatrixUniformization`).

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2609_32345'
```
