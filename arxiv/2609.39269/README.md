# Formalization of *Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service Network Design*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, characterisations, algorithms, integer
program equivalences, variants, and illustrative examples from Alexander Helber, Oliver Bachtler,
and Tom Wüllner, *Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time
Service Network Design* (`arXiv:2609.39269`).

All declarations live in `namespace Papers.arxiv_2609_39269` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Formalization Notes

Source paper: Alexander Helber, Oliver Bachtler, and Tom Wüllner, *Optimal Refinement in Dynamic
Discretisation Discovery for Continuous-Time Service Network Design*, `arXiv:2609.39269`
(math.OC, 2026).

### 1. Missing arc-validity hypothesis in Theorem `characterisation:representable`

- **Location in source**: Theorem,
  `sections/ddd-algo.tex:222-226` (proof at `sections/ddd-algo.tex:227-261`), `arXiv:2609.39269`.
- **Source statement**: For a time discretisation $\mathcal{T}$, a solution $S$ is
  $\mathcal{T}$-representable if and only if $D_S$ contains no $\mathcal{T}$-relaxed too-long path.
- **Note**: In the converse direction (`sections/ddd-algo.tex:250-256`), the proof shows
  $\max h(c_i) \ge \underline{t}_k(a_i)$ and $\min h(c_i) \le \overline{t}_k(a_i)$ and concludes
  $h(c_i) \cap I_k(a_i) \neq \emptyset$. Because $I_k(a_i) = [\underline{t}_k(a_i), \overline{t}_k(a_i)]$
  can be empty when $\underline{t}_k(a_i) > \overline{t}_k(a_i)$, those two inequalities do not
  guarantee $h(c_i) \cap I_k(a_i) \neq \emptyset$ unless $I_k(a_i) \neq \emptyset$ for every
  commodity $k$ and arc $a \in P_k$. Indeed, on a coarse discretisation, the rounding operation
  $\lfloor \cdot \rfloor_{\mathcal{T}_a}$ can drop the relaxed arrival time below
  $\overline{t}(u_i)$ even though $a_i$ itself is too long for commodity $k$.
- **Counterexample (formalized under standard Lean axioms)**:
  `Papers.arxiv_2609_39269.exists_counterexample_representable_without_hasValidArcs` in
  `Papers/arxiv_2609_39269/RepresentableErratum.lean`. On a 4-vertex, 1-commodity instance with
  origin $0$, destination $3$, release $0$, deadline $4$, horizon $5$, arcs
  $(0,1)$ (time $2$), $(1,2)$ (time $2$), $(2,3)$ (time $1$), $(0,2)$ (time $1$), $(1,3)$
  (time $1$), solution path $0 \to 1 \to 2 \to 3$, and coarse discretisation
  $\mathcal{T}_a = \{0, 5\}$ on every arc:
  - every dispatch node satisfies $\underline{t}(u) \le \overline{t}(u)$ (`NoSingleNodeTooLong`),
  - every walk in $D_S$ has relaxed arrival time at most $2 \le \overline{t}(v)$ (so $D_S$ has no
    $\mathcal{T}$-relaxed too-long walk),
  - yet $I_0(1,2) = [2, 1] = \emptyset$, so $S$ is not $\mathcal{T}$-representable.
- **Adjusted formulation (formalized)**:
  `Papers.arxiv_2609_39269.SNDSolution.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong`
  (and `Papers.arxiv_2609_39269.SNDSolution.isRepresentable_iff_no_relaxedTooLong_of_hasValidArcs`)
  in `Papers/arxiv_2609_39269/BasicCharacterisations.lean`: a solution $S$ is
  $\mathcal{T}$-representable if and only if every arc $a$ used by a commodity $k$ has a nonempty
  dispatch interval $I_k(a) \neq \emptyset$ (`SNDSolution.HasValidArcs`) and $D_S$ contains no
  $\mathcal{T}$-relaxed too-long walk. All downstream results in the paper hold without
  modification: the forward direction (`S.IsRepresentable T → no relaxed too-long walk`) holds
  unconditionally, and every R-SND solution already satisfies `HasValidArcs` (because any
  representable solution has $h(c) \cap I_k(a) \neq \emptyset \implies I_k(a) \neq \emptyset$).

## Source & Attribution

- **Title**: *Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service Network Design*
- **Author(s)**: Alexander Helber, Oliver Bachtler, Tom Wüllner
- **Copyright**: Copyright © 2026 Alexander Helber, Oliver Bachtler, Tom Wüllner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39269 (`arXiv:2609.39269v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Covered mathematical content**: Every mathematical definition, observation, lemma, proposition,
  claim, theorem, corollary, algorithm, integer-programming equivalence, variant, and worked
  example in Sections 2–5 and Appendix A of `arXiv:2609.39269` is formalized and proved under
  standard Lean axioms only.
- **Empirical section**: Section 6 (`sections/computational-study.tex`, Computational Study)
  consists solely of empirical runtime experiments, benchmark tables, and performance plots, and
  contains no mathematical theorem claims; Section 7 (`sections/conclusion.tex`) summarizes the
  contributions.
- **Formalization note (`## Formalization Notes`)**: The converse direction of Theorem
  `characterisation:representable` (`sections/ddd-algo.tex:222-226`) omits the arc-validity
  condition $I_k(a) \neq \emptyset$ (`SNDSolution.HasValidArcs`). We formalize both an explicit
  4-vertex counterexample (`exists_counterexample_representable_without_hasValidArcs`) and the
  sharp repaired equivalence (`SNDSolution.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong`),
  with all downstream results holding as stated. See `## Formalization Notes`.

## Module Overview

| Module | Paper Section(s) | Main Contents |
|---|---|---|
| `Defs.lean` | §2, §3, §4.1 | `SNDInstance`, `SNDSolution`, `TimeDiscretisation`, `IsImplementable`, `IsRepresentable`, `dispatchGraph`, real & relaxed arrival times, too-long & minimal too-long walks, `IsEliminated`, `slackConsumption`, `lateness` |
| `BasicCharacterisations.lean` | §2, §3 | Observation `intervals-implementable-dt`, R-SND relaxation/tightness, Observation `ndg-in-out`, Theorem `characterisation:implementable`, Observation `obs:elimination_of_extensions`, minimal TLP corollary, Theorem `characterisation:representable` (forward + adjusted formulation), Observation `obs:eliminated_if_rtl` |
| `RepresentableErratum.lean` | §3 | Finite counterexample (`exists_counterexample_representable_without_hasValidArcs`) showing necessity of `HasValidArcs` in `characterisation:representable` |
| `MinimalTooLong.lean` | §4.1–4.2 | Observation `used-buffer-lateness-minimal-tlp`, Lemma `used-buffer-lateness-minimal-tlp-equiv`, Observation `minimal-tlp-and-rtl-properties`, Lemma `lemma:relaxedtoolongtimepoints`, path-based ORP IP (`mip:pathbased`) equivalence, Theorem `theorem:real_arrival_time_eliminates` |
| `RelaxationNetwork.lean` | §3, App. A | Consolidation merging (`mergeSameInterval`), time-expanded transport/holding network, flow-to-path and path-to-flow bridges |
| `RelaxationMIP.lean` | App. A | R-SND IP (`a:mip`) bidirectional equivalence and simple-path outdegree remark |
| `StrongRelaxationMIP.lean` | §5.2, App. A | Restricted dispatch intervals, stronger R-SND (`IsStrongRepresentable`), relaxation/tightness, commodity-specific $D_{\mathcal{T},k}$ IP equivalence |
| `Variants.lean` | §5.1, §5.3 | Too-long$^*$ & relaxed too-long$^*$ characterisations, significant time points theorem, hitting-set repositioning |
| `TimeExpandedGraph.lean` | §4.3 | $D_{\mathcal{W}'}$ & $D_\mathcal{W}$, acyclicity, lift/projection, Observation `SW-BW-characterisation`, Corollary on $D_\mathcal{W}$ paths, $\pi_w$, Claims 1–3, Theorem `criterion:tetlpg`, subset remark |
| `CandidateGraph.lean` | §4.4 | Algorithm 1 (`constructCandidateGraph`), Lemma `candgraph-contains-exgraph` + size/work bounds, Corollary `arcs-in-exgraph`, `candCap`/`candReq`, Theorem `marking-rule`, Observation `cap-req-recurrences`, Algorithm 2 (`constructTimeExpandedGraph`), $t_{\max}$/$t_{\min}$ & condensation SCC preprocessing |
| `GraphORPMIP.lean` | §4.5 | Arc intervals $I_{w'w}$, Lemma `characterisation-IP-calW-rtl`, graph-based ORP IP (`mip:graphbased`) equivalence |
| `ORPAndPartitionGraph.lean` | §4.6, §5.2 | `ORPSolution`, `IsFeasible`, `IsRORPFeasible`, `IsStrongRORPFeasible`, partition-linking graph $D_\Phi$, Theorem on ORP feasibility via too-short paths, Lemma `lemma:orp_ddd_time_points` |
| `ExamplesBasic.lean` | §2, §3, §5.1 | Running example (`fig:snd-illustration`), eliminated-but-not-relaxed example (`fig:eliminated_but_not_rtl`), shared-arc separation (`example:sharedarc:routes-2`) |
| `PathologicalExample.lean` | §4.2 | Parameterized family (`example:pathological`) for all $n \ge 2$ with $2^{n-1}$ minimal TLPs and $n$-point refinement |
| `ExamplesGraph.lean` | §4.3, §4.4 | Cross-contamination motivation (`fig:motivation-DW`) and marking-rule illustration (`fig:markingrule`) |

## Paper-to-Lean Statement Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2609_39269.*`) |
|---|---|---|
| Observation (`intervals-implementable-dt`) | `sections/snd.tex:81-84` | `SNDSolution.IsImplementableWith.mem_dispatchInterval` |
| Lemma (R-SND relaxation & tightness) | `sections/ddd-algo.tex:37-40` | `SNDSolution.IsImplementable.isRepresentable`, `SNDSolution.isRepresentable_full_iff` |
| Observation (`ndg-in-out`) | `sections/ddd-algo.tex:99-108` | `SNDSolution.inNeighborSet_dispatchGraph_eq`, `SNDSolution.outNeighborSet_dispatchGraph_eq` |
| Theorem (`characterisation:implementable`) | `sections/ddd-algo.tex:125-128` | `SNDSolution.isImplementable_iff_no_tooLong` |
| Observation (`obs:elimination_of_extensions`) | `sections/ddd-algo.tex:169-171` | `SNDInstance.IsEliminated.of_extension`, `SNDInstance.IsEliminated.of_infix` |
| Corollary (minimal TLP implementability) | `sections/ddd-algo.tex:181-183` | `SNDSolution.isImplementable_iff_no_minimalTooLong` |
| Theorem (`characterisation:representable`) | `sections/ddd-algo.tex:222-226` | `SNDSolution.IsRepresentable.no_relaxedTooLong`, `SNDSolution.isRepresentable_iff_hasValidArcs_and_no_relaxedTooLong`, `exists_counterexample_representable_without_hasValidArcs` |
| Observation (`obs:eliminated_if_rtl`) | `sections/ddd-algo.tex:267-269` | `SNDInstance.isEliminated_of_isRelaxedTooLong` |
| Example (`fig:eliminated_but_not_rtl`) | `sections/ddd-algo.tex:271-319` | `elimNotRTLWalkW_isMinimalTooLong`, `elimNotRTLWalkW_not_isRelaxedTooLong`, `elimNotRTLWalkW_isEliminated` |
| Observation (`used-buffer-lateness-minimal-tlp`) | `sections/refinement.tex:41-48` | `isMinimalTooLong_lateness_and_slackConsumption` |
| Lemma (`used-buffer-lateness-minimal-tlp-equiv`) | `sections/refinement.tex:57-64` | `isMinimalTooLong_iff_lateness_slackConsumption` |
| Observation (`minimal-tlp-and-rtl-properties`) | `sections/refinement.tex:78-82` | `edt_lt_walkRelaxedTime_of_isMinimalTooLong` |
| Lemma (`lemma:relaxedtoolongtimepoints`) & `mip:pathbased` | `sections/refinement.tex:93-150` | `SNDInstance.isRelaxedTooLong_iff_exists_timePoints`, `SNDInstance.mem_walkArcInterval_of_timePoints`, `SNDInstance.pathBasedIP_feasible_iff_all_relaxedTooLong` |
| Theorem (`theorem:real_arrival_time_eliminates`) | `sections/refinement.tex:158-161` | `SNDInstance.isRelaxedTooLong_of_realArrivalTime_mem` |
| Example (`example:pathological`) | `sections/refinement.tex:170-207` | `pathologicalSol_card_minimalTooLong`, `pathologicalDisc_all_minimalTooLong_relaxedTooLong` |
| Example (`fig:motivation-DW`) | `sections/refinement.tex:218-277` | `crossContamSol_naiveNodePropagation_crossContamination`, `crossContamSol_teGraph_resolves_crossContamination` |
| Observation (`SW-BW-characterisation`) | `sections/refinement.tex:302-309` | `inNeighborSet_teGraph_eq_empty_iff`, `outNeighborSet_teGraph_eq_empty_iff` |
| Corollary ($D_\mathcal{W}$ start-to-boundary paths) | `sections/refinement.tex:314-322` | `isTooLong_projTEWalk_teGraph_of_start_boundary`, `mem_teBoundaries_of_isTooLong_projTEWalk` |
| Claims 1–3 & Theorem (`criterion:tetlpg`) | `sections/refinement.tex:346-425` | `teRelaxedTimeOf_le_walkRelaxedTime`, `exists_path_realising_teRelaxedTime`, `edt_le_teRelaxedTime`, `all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt`, `all_mem_relaxedTooLong_of_teRelaxedTimeOf_gt_ldt` |
| Algorithm 1 & Lemma (`candgraph-contains-exgraph`) | `sections/refinement.tex:439-478` | `constructCandidateGraph`, `teGraph_le_candGraph`, `card_constructCandidateGraph_verts_le`, `card_constructCandidateGraph_arcs_le`, `card_constructCandidateGraph_work_le` |
| Corollary (`arcs-in-exgraph`) | `sections/refinement.tex:491-494` | `teGraph_adj_iff_exists_candWalk` |
| Theorem (`marking-rule`) | `sections/refinement.tex:524-529` | `teGraph_adj_iff_marking_rule` |
| Example (`fig:markingrule`) | `sections/refinement.tex:541-594` | `markingRuleSol_figure_req_cap_labels`, `markingRuleSol_figure_arc_verdicts`, `markingRuleSol_isolated_nodes` |
| Observation (`cap-req-recurrences`) & Algorithm 2 | `sections/refinement.tex:597-641` | `candCap_of_not_mem_candStarts`, `candReq_of_mem_candBoundaries`, `candReq_of_not_mem_candBoundaries`, `constructTimeExpandedGraph`, `mem_constructTimeExpandedGraph_arcs_iff`, `card_constructTimeExpandedGraph_le` |
| Preprocessing ($t_{\max}, t_{\min}$, SCCs) | `sections/refinement.tex:642-655` | `extendedLe_tMax_tMin_iff`, `not_isTooLong_of_mem_of_tMax_le_tMin`, `exists_tooLong_of_scc_cycle`, `tMax_recurrence` |
| Lemma (`characterisation-IP-calW-rtl`) & `mip:graphbased` | `sections/refinement.tex:660-712` | `all_minimalTooLong_relaxedTooLong_iff_exists_teGraphTimeWitness`, `mem_teArcInterval_of_teGraphTimeWitness`, `graphORPIP_feasible_iff_all_minimalTooLong_relaxedTooLong` |
| Theorem (ORP feasibility via too-short paths) | `sections/refinement.tex:785-787` | `ORPSolution.orp_feasible_iff_no_tooShort` |
| Lemma (`lemma:orp_ddd_time_points`) | `sections/refinement.tex:822-825` | `ORPSolution.not_isRORPFeasible_of_tooShort_mem`, `ORPSolution.not_isStrongRORPFeasible_of_tooShort_mem` |
| Too-long$^*$ & relaxed too-long$^*$ variants | `sections/variants.tex:6-52` | `SNDSolution.isImplementable_iff_no_tooLongStar`, `SNDSolution.isRepresentable_iff_no_relaxedTooLongStar_of_hasValidArcs`, `SNDInstance.isEliminated_of_isRelaxedTooLongStar`, `sharedArcDisc_separates_star_from_standard` |
| Stronger R-SND & R-ORP relaxation | `sections/variants.tex:54-79` | `SNDSolution.IsImplementable.isStrongRepresentable`, `SNDSolution.isStrongRepresentable_full_iff`, `StrongRSNDIPFeasible.exists_strongRepresentable_solution`, `ORPSolution.IsFeasible.isStrongRORPFeasible`, `ORPSolution.isStrongRORPFeasible_full_iff` |
| Theorem (Significant time points) & hitting set | `sections/variants.tex:81-98` | `SNDInstance.significant_time_points`, `not_consolidated_of_repositioned_hittingSet` |
| Appendix A R-SND IP (`a:mip`) & simple-path remark | `sections/relaxation-mip.tex:1-84` | `SNDSolution.IsRepresentableWith.exists_rsndIPFeasible`, `RSNDIPFeasible.exists_representable_solution`, `RSNDIPFeasible.simplePath_iff_available_outdegree` |
