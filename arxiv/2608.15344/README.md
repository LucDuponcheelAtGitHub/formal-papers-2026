# Formalization of `arXiv:2608.15344`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *A Harris recurrent continuous-time Markov process without wide-sense regenerative structure* by Yanlin Qu and Peter Glynn (`arXiv:2608.15344`). All definitions, constructions, lemmas, propositions, theorems, and corollaries are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, with all declarations scoped inside `namespace Papers.arxiv_2608_15344`.

## Source & Attribution

- **Title**: *A Harris recurrent continuous-time Markov process without wide-sense regenerative structure*
- **Author(s)**: Yanlin Qu, Peter Glynn
- **Copyright**: Copyright © 2026 Yanlin Qu, Peter Glynn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.15344 (`arXiv:2608.15344v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of the Main Results

The formalization establishes Theorem 1 (`\label{thm_main}` in `aap-template.tex`) in `Papers.arxiv_2608_15344.exists_harrisRecurrent_not_wideSenseRegenerative` and its concrete instantiation `Papers.arxiv_2608_15344.stateSpace_harrisRecurrent_strongMarkov_not_wideSenseRegenerative`:

1. **State space and dynamics**: $\mathcal{V} = \{0, 1\}^{\mathbb{N}}$ carries the atomless fair coin-flip product measure $\mu$, directed edges $(u, v) \in \mathcal{V}^2$ are assigned $\mathbb{Q}$-linearly independent lengths $l(u, v) \in [1, 2]$ from an explicitly constructed Cantor set $L_0 \subseteq [1, 2]$, and the process evolves at unit speed along directed edges in the compact separable metric space $\mathcal{S} = \mathcal{V}^2 \times \mathbb{T}$ with càdlàg paths in $D([0, \infty), \mathcal{S})$.
2. **Strong Markov property**: Path laws $x \mapsto P_x$ form a Markov kernel satisfying `IsStrongMarkov pathLaw` with respect to the usual augmented natural filtration on Skorokhod path space (`augPathFiltration`), proved via the completed mark filtration $(\mathcal{H}_n)$, the counting-stopped filtration $\mathcal{G}_t = \mathcal{H}_{N_t}$, and $\mathcal{G}_\tau \subseteq \mathcal{H}_{N_\tau}$.
3. **Harris recurrence**: With respect to the expected edge occupation measure $\eta$ (`occupationMeasure`, with $1 \le \eta(\mathcal{S}) \le 2$), `harrisRecurrent_counterexample` proves `IsHarrisRecurrent pathLaw` using the strong law of large numbers along odd-indexed edge traversals.
4. **Time rigidity and failure of wide-sense regeneration**: Using the algebraic decoder (`algebraicDecoder`), conditional collision (`conditional_collision`), and independence constancy (`ae_eq_const_of_indep_of_eq_on`), `time_rigidity` shows that any finite random time $T$ independent of $X(T)$ on a probability extension preserving $P_x$ is almost surely constant. Consequently `marginal_law_ne` separates all distinct-time marginals and `not_isWideSenseRegenerative` shows $P_x$ is not wide-sense regenerative for every $x \in \mathcal{S}$.

## Module Map & Paper Correspondence

All modules live under `Papers/arxiv_2608_15344/` and are re-exported by `Papers/arxiv_2608_15344.lean`.

| Module | Source Section / Labels | Key Declarations |
| :--- | :--- | :--- |
| `CantorIndependent.lean` | §2, §5 (`\label{sec_cantor}`, `\eqref{eqn_cantor}`) | `VertexSpace`, `interleave`, `vertexMeasure`, `noAtoms_vertexMeasure`, `cantorEmbed`, `rationallyIndependentCantorSet`, `cantorHomeomorph`, `linearIndependent_rationallyIndependentCantorSet`, `edgeLen`, `edgeLen_linearIndependent` |
| `CollisionLemmas.lean` | §4 Lemma 2, Lemma 3, §6.2 | `measurable_list_getElem?`, `measurable_kernel_singleton`, `conditional_collision`, `ae_eq_const_of_indep_of_eq_on` |
| `AlgebraicDecoder.lean` | §4 Lemma 1, §6.1 | `IsSimplePath`, `pathLength`, `algebraicDecoder`, `algebraicDecoder_spec`, `measurable_algebraicDecoder` |
| `SkorokhodApprox.lean` | §6.3–6.4 background | `pwLin`, `mkPwLinTimeChange`, `ratStepPath`, `exists_ratStepPath_cost_lt` |
| `SkorokhodBorel.lean` | §1 Def. 2 ($\Theta_t$), §6.3–6.4 | `cylindricalMeasurableSpace`, `borel_skorokhod_eq_cylindrical`, `measurable_skorokhod_eval`, `measurable_skorokhod_eval_prod`, `shiftSkorokhod`, `measurable_shiftSkorokhod` |
| `Dynamics.lean` | §2, §4 ($\gamma, \beta, \alpha, r$), §6.4 | `CircleSpace`, `StateSpace`, `SkorokhodState`, `remTime`, `elapsedTime`, `jumpTime`, `stepIndex`, `pathEval`, `isCadlag_pathEval`, `constructPath`, `markProdMeasure`, `pathKernel`, `pathLaw` |
| `HarrisRecurrence.lean` | §1 Def. 1, §3 (`\label{sec_harris}`, Prop. 1 `\label{prop_harris}`) | `IsHarrisRecurrent`, `edgeOccupationTime`, `occupationMeasure`, `occupationMeasure_ne_zero`, `harrisRecurrent_counterexample` |
| `PathExtraction.lean` | §1 Def. 2, §6.3 | `natSkorokhodFiltration`, `IsRandomizedStoppingTime`, `IsWideSenseRegenerative`, `pathStepData`, `measurable_pathStepData`, `pathJumpCount`, `completedVertexPath`, `measurable_completedVertexPath` |
| `MarkFiltration.lean` | §6.4 (`\label{sec_details}`, `\eqref{eqn_GH}`) | `markFiltration`, `IsMarkStoppingTime`, `stoppedMarkSigma`, `jumpCount`, `rightContFiltration`, `stoppedJumpCount`, `dyadicApprox`, `stoppedSigma_le_stoppedMarkSigma` |
| `StrongMarkov.lean` | §6.4 (`\label{sec_details}`, `\eqref{eqn_tau}`) | `tailVertices`, `indep_stoppedSigma_tailVertices`, `constructPath_shift`, `isStronglyProgressive_constructPath`, `strongMarkov_rightContFiltration`, `augmentedNatFiltration`, `strongMarkov_augmentedNatFiltration` |
| `PathStrongMarkov.lean` | §1 Thm. 1, §6.4 | `rawPathFiltration`, `augPathFiltration`, `IsStrongMarkov`, `isStrongMarkov_pathLaw` |
| `TimeRigidity.lean` | §4 Prop. 2 (`\label{prop_rigidity}`, `\eqref{eqn_T}`) | `time_rigidity` |
| `RigidityAndMain.lean` | §4 Cor. 1, §1 Thm. 1 | `marginal_law_ne`, `ae_eval_zero_pathLaw`, `not_isWideSenseRegenerative`, `stateSpace_harrisRecurrent_strongMarkov_not_wideSenseRegenerative`, `exists_harrisRecurrent_not_wideSenseRegenerative` |

## Modeling Notes

- **Elementary Cantor set construction**: Section 2 of the preprint invokes Mycielski (1964) for a linearly independent Cantor subset of the middle-third Cantor set and provides an elementary self-contained construction $L_0 \subseteq [1, 2]$ in Section 5. The formalization proves the elementary Section 5 construction directly (`rationallyIndependentCantorSet`) and defines `edgeLen` from it via `interleave` and `cantorHomeomorph`.
- **Canonical representations**: The unit circle $\mathbb{T}$ is represented by `UnitAddCircle`, finite simple paths by `List VertexSpace` with `p ≠ [] ∧ p.Nodup`, the cemetery extension $\mathcal{V} \cup \{\partial\}$ by `Option VertexSpace`, and càdlàg paths by `ProbabilityTheory.SkorokhodSpace StateSpace` endowed with its Borel $\sigma$-algebra (proved equal to the cylindrical $\sigma$-algebra in `SkorokhodBorel.lean`).

## Formalization Notes

Source checked: `aap-template.tex` (`arXiv:2608.15344`, compiled content through `\end{document}` at line 1038).
