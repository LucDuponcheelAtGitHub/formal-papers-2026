# Dynamics of Self-Maps in Their Primal Topologies (`arXiv:2601.15264`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of José C. Martín, *"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`, 2026-01-21) in Lean 4.

## Formalization Notes

Source: José C. Martín, *"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`, 2026-01-21; compiled `Martin_DynSelfMapsInTheirPrimalTopologies.tex`).

Two minor statement discrepancies occur in Section 2 (`sec-prel`). Both have Lean counterexamples on canonical spaces satisfying all standing hypotheses of the paper and repaired sharp statements formalized in [`Preliminaries.lean`](Papers/arxiv_2601_15264/Preliminaries.lean). All theorems in Sections 3 and 4 hold without modification (in particular, Alexandroff spaces are first-countable, so sequential $\omega$-limit characterizations apply directly in the Alexandroff and primal-topology settings).

### 1. Intersection vs. Union in Almost Periodicity (Section 2, line 96)

- **Source location**: `Martin_DynSelfMapsInTheirPrimalTopologies.tex`, line 96 (`arXiv:2601.15264`).
- **Note**: The source states: *"A point $x \in X$ is almost periodic if and only if for every neighborhood $U$ of $x$ there exists $m \in \mathbb{N}$, such that $\mathcal{O}(x) \subseteq \bigcap\{f^{-i}(U): 0 \le i \le m\}$."* Writing an intersection $\bigcap_{0 \le i \le m} f^{-i}(U)$ instead of a union $\bigcup_{0 \le i \le m} f^{-i}(U)$ requires every point of $\mathcal{O}(x)$ to visit $U$ at all times $0 \le i \le m$ simultaneously (in particular, forcing $x$ and $f(x)$ into $U$ whenever $m \ge 1$, and $f(x) \in U$ even for $m = 0$ since $f(x) \in \mathcal{O}(x)$).
- **Counterexample**: [`erratum_almostPeriodic_iInter_counterexample`](Papers/arxiv_2601_15264/Preliminaries.lean) exhibits the 2-point discrete space `ZMod 2` with the continuous involution $f(z) = z + 1$, $x = 0$, and open neighborhood $U = \{0\}$: the point $0$ is uniformly recurrent (almost periodic), yet $\mathcal{O}(0) = \{0, 1\} \not\subseteq \bigcap_{0 \le i \le m} f^{-i}(\{0\})$ for every $m \in \mathbb{N}$ because $f(0) = 1 \notin \{0\} = f^{-0}(\{0\})$.
- **Formalized statement**: [`isUniformlyRecurrentPt_iff_iUnion_preimage`](Papers/arxiv_2601_15264/Preliminaries.lean) proves the equivalence with $\bigcup_{0 \le i \le m} f^{-i}(U)$: a point $x \in X$ is uniformly recurrent (`Dynamics.IsUniformlyRecurrentPt f x`) if and only if for every $U \in \mathcal{N}(x)$ there exists $m \in \mathbb{N}$ such that $\mathcal{O}_f(x) \subseteq \bigcup_{i \le m} f^{-[i]}(U)$.

### 2. Sequential Characterization of $\omega(x)$ Without First-Countability (Section 2, lines 117–121)

- **Source location**: `Martin_DynSelfMapsInTheirPrimalTopologies.tex`, lines 117–121 (`arXiv:2601.15264`).
- **Note**: On a general topological space $X$ without countability hypotheses, the source states: *"$y \in \omega(x)$ if and only if there is a sequence $\{n_k\} \subseteq \mathbb{N}$, such that $\lim_{k \to \infty} n_k = \infty$ and $y \in \lim \{f^{n_k}(x)\}_{k \in \mathbb{N}}$, i.e. $\{f^{n_k}(x)\}_{k \in \mathbb{N}}$ converges to $y$."* While the existence of such a convergent subsequence always implies $y \in \omega(x)$, the forward implication requires a first-countability hypothesis at $y$ (it fails in general compact Hausdorff spaces).
- **Counterexample**: [`erratum_omegaSet_sequential_counterexample`](Papers/arxiv_2601_15264/Preliminaries.lean) considers the compact Hausdorff product space $X = \mathrm{Set}\,\mathbb{N} \to \mathrm{Bool}$ with the continuous shift $f(\varphi)(S) = \varphi(\mathrm{succ}^{-1}(S))$ and $x_0(S) = \mathbf{1}_{0 \in S}$. By compactness, $\omega(x_0)$ is nonempty, yet for every sequence $n : \mathbb{N} \to \mathbb{N}$ with $n_k \to \infty$ and every $y \in X$, $f^{[n_k]}(x_0)$ does not converge to $y$ (taking a strictly increasing subsequence $(n_{\varphi(j)})$ and evaluating at $S = \{n_{\varphi(2j)} \mid j \in \mathbb{N}\}$ alternates between `true` and `false`).
- **Amended statements**: [`mem_omegaSet_of_tendsto_subseq`](Papers/arxiv_2601_15264/Preliminaries.lean) establishes the reverse implication on arbitrary topological spaces, while [`mem_omegaSet_iff_exists_tendsto_subseq`](Papers/arxiv_2601_15264/Preliminaries.lean) and [`mem_omegaSet_iff_exists_strictMono_tendsto`](Papers/arxiv_2601_15264/Preliminaries.lean) establish the full equivalence under `[FirstCountableTopology X]`.

## Source & Attribution

- **Title**: *Dynamics of self-maps in their primal topologies*
- **Author(s)**: José C. Martín
- **Copyright**: Copyright © 2026 José C. Martín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.15264 (`arXiv:2601.15264v1`, 2026-01-21; arXiv math.DS (2026))
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Covers the complete compiled LaTeX manuscript (`Martin_DynSelfMapsInTheirPrimalTopologies.tex` through `\end{document}`): Section 2 (`sec-prel`), Section 3 (`sec-alex`), and Section 4 (`sec-prim`, including Examples 9, 10, and 11 / `exa-1`).
- **Statement discrepancies**: Two over-general statements in Section 2 are documented with formal Lean counterexamples and amended formulations in `## Formalization Notes`. All downstream results in Sections 3 and 4 remain valid as stated in the source.

## Section-to-Module Map

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`sec-prel`): orbits, preorbits, recurrence, mixing, limit sets, quasi-uniform stability, chaos, proximal pairs | [`Preliminaries.lean`](Papers/arxiv_2601_15264/Preliminaries.lean) | `orbit`, `Preorbit`, `IsQuasiPeriodicPt`, `IsMartinsTransitive`, `IsTopologicallyErgodic`, `IsWeaklyMixing`, `IsStronglyMixing`, `nonwanderingSet`, `omegaSet`, `IsLyapunovStable`, `IsSensitiveToInitialConditions`, `IsAYChaotic`, `IsDChaotic`, `asymptoticSet`, `syProximalSet`, `proximalSet`, `erratum_almostPeriodic_iInter_counterexample`, `isUniformlyRecurrentPt_iff_iUnion_preimage`, `erratum_omegaSet_sequential_counterexample`, `mem_omegaSet_iff_exists_tendsto_subseq` |
| Section 3 (`sec-alex`): Alexandroff dynamics, quasi-periodic/eventually periodic points, specialization quasi-uniformity, Lyapunov stability, proximal coincidence | [`Alexandrov.lean`](Papers/arxiv_2601_15264/Alexandrov.lean) | `mem_nhds_iff_nhdsKer_singleton_subset`, `isQuasiPeriodicPt_of_iterate_mem_nhdsKer`, `mem_singlePreperiodicSet_of_iterate_mem_nhdsKer`, `isQuasiPeriodicPt_of_isRecurrentPt`, `mem_singlePreperiodicSet_of_isRecurrentPt`, `specializationQuasiUniformity_eq_sUnion_compatible`, `isLyapunovStable_of_alexandrovDiscrete`, `not_isSensitiveToInitialConditions_of_alexandrovDiscrete`, `not_isAYChaotic_of_alexandrovDiscrete`, `asymptotic_syProximal_proximal_eq_specialization` |
| Section 4 (`sec-prim`): primal topology $\tau_f$, $\Omega(f)$, connected components, minimal sets, transitivity, ergodicity & three-type classification, mixing equivalence, preorder `triRel` | [`PrimalDynamics.lean`](Papers/arxiv_2601_15264/PrimalDynamics.lean) | `primalTopology`, `primalQuasiUniformity`, `isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology`, `nonwanderingSet_primalTopology_eq_limitSet`, `connectedComponent_primalTopology_eq_funcGraphComp`, `recurrentSet_primalTopology_eq_periodicPts`, `isMinimalSubset_primalTopology_iff`, `isMartinsTransitive_primalTopology_iff`, `isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total`, `isTopologicallyErgodic_primalTopology_classification`, `isTopologicallyErgodic_iff_isStronglyMixing_primalTopology`, `triRel`, `proximalSet_primalQuasiUniformity_eq_triRel`, `triRel_inter_prod_eq_iff_exists_periodicPts`, `triRel_subset_proximalSet_of_isCompatibleQuasiUniformity` |
| Section 4 Examples 9 & 10 (`shiftDivMap`, `modShiftDivMap`) and spine conjugacies | [`Examples.lean`](Papers/arxiv_2601_15264/Examples.lean) | `shiftDivMap`, `connectedSpace_primalTopology_shiftDivMap`, `nonwanderingSet_primalTopology_shiftDivMap`, `recurrentSet_primalTopology_shiftDivMap`, `not_isMinimalSubset_primalTopology_shiftDivMap`, `modShiftDivMap`, `connectedSpace_primalTopology_modShiftDivMap`, `recurrentSet_primalTopology_modShiftDivMap_eq_prod`, `isMinimalSubset_primalTopology_modShiftDivMap_iff_eq_prod`, `exists_homeomorph_shiftDivMap_of_spine`, `exists_homeomorph_modShiftDivMap_of_spine` |
| Section 4 Example 11 (`exa-1`): $z \mapsto z^m$ on `Circle` in usual & primal topologies | [`CircleExample.lean`](Papers/arxiv_2601_15264/CircleExample.lean) | `circlePow`, `isCompatibleQuasiUniformity_uniformity_circle`, `isSensitiveToInitialConditions_circlePow`, `dense_periodicPts_circlePow`, `exists_omegaSet_eq_univ_circlePow`, `isDChaotic_circlePow`, `nonwanderingSet_circlePow`, `nonwanderingSet_primalTopology_circlePow`, `uncountable_range_connectedComponent_primalTopology_circlePow`, `not_isMartinsTransitive_primalTopology_circlePow`, `isLyapunovStable_primalTopology_circlePow`, `not_isAYChaotic_restrict_connectedComponent_subtype_circlePow`, `connectedComponent_conjugate_modShiftDivMap_circlePow`, `connectedComponent_conjugate_shiftDivMap_circlePow` |

## Namespace

All paper-specific definitions, lemmas, theorems, and local instances reside inside `Papers.arxiv_2601_15264`. The top-level module [`Papers.arxiv_2601_15264`](Papers/arxiv_2601_15264/) re-exports all five submodules.
