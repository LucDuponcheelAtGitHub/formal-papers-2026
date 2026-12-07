# Sets of Ramsey-Limit Points and IP-Limit Points (`arXiv:2601.12187v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Sets of Ramsey-limit points and IP-limit points*
- **Authors**: Rafał Filipów, Adam Kwela, and Paolo Leonetti
- **Source**: https://arxiv.org/abs/2601.12187 (`arXiv:2601.12187v1`); *Proceedings of the American Mathematical Society* (2026), DOI: https://doi.org/10.1090/proc/17799
- **Copyright**: Copyright © 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti (retained under the source license).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is licensed without warranties of any kind pursuant to Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2601_12187.lean` and `Papers/arxiv_2601_12187/`, together with this `README.md`, constitute an AI-generated formalization adapted from the `arXiv:2601.12187v1` preprint.
- **Non-Endorsement**: Nothing in this formalization implies endorsement by the original authors or licensors.

## Mathematical Scope

This directory provides a complete, unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) of all definitions, propositions, examples, remarks, corollaries, and main theorems of `arXiv:2601.12187v1`. All declarations live strictly inside `namespace Papers.arxiv_2601_12187`, reusing canonical carriers including `MeasureTheory.AnalyticSet`, `PolishSpace`, `Set.finiteSums` (`PaperLib.Combinatorics.Ramsey.FiniteSums`), and `Set.IsFreeIdeal` (`PaperLib.SetTheory.CantorIdeal.Basic`). No external megatheorems or open-conjecture hypotheses are assumed, and no sections of the paper are omitted.

In Theorems 4.2 and 4.3, the paper assumes that $X$ is an uncountable Polish space; because the Souslin-scheme and prefix-encoding arguments never invoke uncountability of $X$, the Lean theorems establish both results more generally for every Polish space `[TopologicalSpace X] [PolishSpace X]`.

### Main Results Formalized

1. **Partition regular functions, generated ideals, and convergence (Sections 1–2)**:
   - Space $[\Omega]^\omega$ (`Papers.arxiv_2601_12187.InfiniteSubset`) embedded into Cantor space `Ω → Bool`, its $G_\delta$ range characterization, and `PolishSpace` / `StandardBorelSpace` instances for countably infinite $\Omega$.
   - Free ideals containing all finite sets (`Papers.arxiv_2601_12187.SetIdeal`, backed by `Set.IsFreeIdeal`), partition regular functions (`Papers.arxiv_2601_12187.PartitionRegularFun`), generated ideals $\mathcal{I}_\rho$, and canonical recovery $\mathcal{I} = \mathcal{I}_{\rho_{\mathcal{I}}}$.
   - Inclusion chain $\Lambda_x(\mathcal{I}_\rho) \subseteq \Lambda_x(\rho) \subseteq \Gamma_x(\rho)$ (Proposition 2.4, `Papers.arxiv_2601_12187.PartitionRegularFun.idealLimitPoints_subset_limitPoints_and_clusterPoints`).
   - Dyadic valuation sequence $x_0 = 1/3$, $x_n = 2^{-\nu_2(n)}$ in $[0, 1]$ with $\Lambda_x(\mathcal{H}) = \emptyset$ and $0 \in \Lambda_x(\mathsf{FS})$ (Example 2.5, `Papers.arxiv_2601_12187.limitPoints_hindmanIdeal_ne_limitPoints_finiteSumsFun_dyadicExampleSeq`).
2. **$P$-like properties and metric characterizations (Section 3)**:
   - Equivalence $\rho \text{ is } P^+ \iff (\rho \text{ is } P^{\,|} \land \rho \text{ is } P^-)$ (Proposition 3.1, `Papers.arxiv_2601_12187.PartitionRegularFun.isPPlus_iff_isPBar_and_isPMinus`).
   - Metric characterizations of $P^+$, $P^{\,|}$, and (under local compactness) $P^-$ in metric spaces with an accumulation point (Proposition 3.2), together with sharpness of local compactness in Proposition 3.2(iii) (Remark 3.3, `Papers.arxiv_2601_12187.exists_not_locallyCompact_isPMinus_isolated_clusterPoint_notMem_limitPoints`).
   - Proof that both $\mathsf{r}$ and $\mathsf{FS}$ satisfy $P^-$ and fail $P^+$ (and hence fail $P^{\,|}$), yielding Corollary 3.4.
3. **Analyticity and full attainment in Polish spaces (Section 4)**:
   - Analyticity $\mathscr{L}_X(\rho) \subseteq \Sigma^1_1(X)$ whenever $\mathcal{F} \subseteq [\Omega]^\omega$ is analytic and $\rho$ is Borel measurable (Proposition 4.1, `Papers.arxiv_2601_12187.PartitionRegularFun.limitPointsFamily_subset_analyticSet`).
   - Simultaneous realization $C = \Lambda_y(\mathsf{r}) = \Lambda_y(\mathcal{R})$ and $C = \Lambda_x(\mathsf{FS}) = \Lambda_x(\mathcal{H})$ of every nonempty analytic subset $C \subseteq X$ of any Polish space $X$, yielding
     $$\mathscr{L}_X(\mathsf{FS}) = \mathscr{L}_X(\mathcal{H}) = \mathscr{L}_X(\mathsf{r}) = \mathscr{L}_X(\mathcal{R}) = \Sigma^1_1(X)$$
     (Theorems 4.2 and 4.3, `Papers.arxiv_2601_12187.exists_ramseyLimitPoints_eq_of_analyticSet`, `Papers.arxiv_2601_12187.exists_hindmanLimitPoints_eq_of_analyticSet`, and `Papers.arxiv_2601_12187.limitPointsFamily_finiteSums_hindman_ramsey_eq_analyticSet`), together with concrete realizations of $\mathbb{Q} \subseteq \mathbb{R}$.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 4 topological setup: $[\Omega]^\omega \subseteq 2^\Omega$, $G_\delta$, Polish space | `Papers/arxiv_2601_12187/InfiniteSubset.lean` | `Papers.arxiv_2601_12187.InfiniteSubset`, `InfiniteSubset.toCantor`, `InfiniteSubset.isGδ_range_toCantor`, `InfiniteSubset.instPolishSpace` |
| Sections 1–2: ideals, partition regular functions, $[\mathbb{N}]^2$, finite sums, IP-sets | `Papers/arxiv_2601_12187/Defs.lean` | `Papers.arxiv_2601_12187.SetIdeal`, `PartitionRegularFun`, `PartitionRegularFun.generatedIdeal`, `SetIdeal.toPartitionRegularFun`, `NatPair`, `pairSubsets`, `IsIPSet` |
| Sections 2–3: $\Gamma_x(\rho)$, $\Lambda_x(\rho)$, Proposition 2.4, $P$-like definitions | `Papers/arxiv_2601_12187/Convergence.lean` | `PartitionRegularFun.clusterPoints`, `PartitionRegularFun.limitPoints`, `PartitionRegularFun.limitPointsFamily`, `PartitionRegularFun.idealLimitPoints_subset_limitPoints_and_clusterPoints`, `PartitionRegularFun.IsPPlus`, `IsPMinus`, `IsPBar` |
| Section 3: Propositions 3.1 & 3.2 | `Papers/arxiv_2601_12187/PLike.lean` | `PartitionRegularFun.isPPlus_iff_isPBar_and_isPMinus`, `isPPlus_iff_forall_limitPoints_eq_clusterPoints`, `isPBar_iff_forall_isClosed_limitPoints`, `isPMinus_iff_forall_isolated_clusterPoints_mem_limitPoints` |
| Section 3: Remark 3.3 (sharpness of local compactness) | `Papers/arxiv_2601_12187/PLikeSharpness.lean` | `fiberFinIdeal`, `FanGridSpace`, `fanGridSeq`, `exists_not_locallyCompact_isPMinus_isolated_clusterPoint_notMem_limitPoints` |
| Sections 1–4: Ramsey pairs $\mathsf{r}$, $\mathcal{R}$, analyticity, $P^-$ / $\neg P^+$ | `Papers/arxiv_2601_12187/Ramsey.lean` | `ramseyPairsFun`, `ramseyIdeal`, `analyticSet_coideal_ramseyIdeal`, `isPMinus_ramseyPairsFun`, `not_isPPlus_ramseyPairsFun` |
| Sections 1–4: finite sums $\mathsf{FS}$, $\mathcal{H}$, analyticity, $P^-$ / $\neg P^+$ | `Papers/arxiv_2601_12187/Hindman.lean` | `finiteSumsFun`, `hindmanIdeal`, `analyticSet_coideal_hindmanIdeal`, `isPMinus_finiteSumsFun`, `not_isPPlus_finiteSumsFun` |
| Section 2: Example 2.5 (dyadic valuation sequence) | `Papers/arxiv_2601_12187/DyadicExample.lean` | `dyadicExampleSeq`, `limitPoints_hindmanIdeal_dyadicExampleSeq`, `zero_mem_limitPoints_finiteSumsFun_dyadicExampleSeq`, `limitPoints_hindmanIdeal_ne_limitPoints_finiteSumsFun_dyadicExampleSeq` |
| Section 4: Proposition 4.1, Baire prefixes, Souslin schemes | `Papers/arxiv_2601_12187/AnalyticSouslin.lean` | `PartitionRegularFun.analyticSet_limitPoints`, `PartitionRegularFun.limitPointsFamily_subset_analyticSet`, `exists_souslinScheme_of_analyticSet`, `exists_metric_souslinScheme_of_analyticSet` |
| Section 4: prefix-monotone bijections & very sparse powers of $4$ | `Papers/arxiv_2601_12187/SparseEncoding.lean` | `natEquivListNat`, `infSetEquivListNat`, `fourPowSet`, `fourPowSupport`, `add_sum_notMem_finiteSums_fourPowSet_of_inter_nonempty` |
| Section 3 Corollary 3.4 & Section 4 Theorem 4.2 | `Papers/arxiv_2601_12187/RamseyMain.lean` | `exists_limitPoints_ramseyPairsFun_ne_clusterPoints`, `exists_not_isClosed_limitPoints_ramseyPairsFun`, `isolated_clusterPoints_mem_limitPoints_ramseyPairsFun`, `exists_ramseyLimitPoints_eq_of_analyticSet`, `ramseyLimitPointsFamily_eq_ramseyIdeal_and_analyticSet`, `exists_real_ramseyLimitPoints_eq_ratCast_range` |
| Section 4 Theorem 4.3 & joint five-way family identity | `Papers/arxiv_2601_12187/HindmanMain.lean` | `exists_hindmanLimitPoints_eq_of_analyticSet`, `hindmanLimitPointsFamily_eq_hindmanIdeal_and_analyticSet`, `limitPointsFamily_finiteSums_hindman_ramsey_eq_analyticSet`, `exists_real_hindmanLimitPoints_eq_ratCast_range` |
| Paper umbrella | `Papers/arxiv_2601_12187.lean` | Re-exports all twelve modules above |
