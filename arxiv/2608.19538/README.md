# Formalization of arXiv:2608.19538

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jiaqi Mao, *"A simple and practical $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs"* (`arXiv:2608.19538`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

**Scope summary:** All well-posed definitions, preliminaries, and sound theoretical results in `main.tex` are formalized and proved in full (Definitions 2.1–2.2, Chung–Lu model, Lemma 2.3, Lemma 2.4, Algorithm 1 with its $\frac{3}{4}$-degree-volume pruning partition, sound Section 4.1 bounds, and the intended w.h.p. form of Claim 4.1). Both headline theoretical claims—**Theorem 1.1** (`\label{theo:main}`, lines 497–499) and **Theorem 1.2** (`\label{theo:preproc}`, lines 502–504)—are false as stated under the paper's Section 2 Chung–Lu power-law hypotheses; both are formally refuted under standard Lean axioms on an explicit Chung–Lu power-law family (`Papers.arxiv_2608_19538.canonicalPowerLawFamily`) whose standing hypotheses are jointly witnessed unconditionally (`Papers.arxiv_2608_19538.canonicalPowerLaw_nonvacuity`). The empirical benchmark summary (**Claim: Performance on real graphs**, lines 506–509, Section 5) reports runtime experiments on SNAP and synthetic datasets rather than a mathematical theorem and is outside the scope of theorem proving.

## Source & Attribution

- **Title**: *A simple and practical $o(\sqrt{n})$-time algorithm for shortest paths in power law graphs*
- **Author(s)**: Jiaqi Mao
- **Copyright**: Copyright © 2026 Jiaqi Mao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19538 (`arXiv:2608.19538v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Claim 4.1 (`\label{claim:coreroute}`, `main.tex:771-776` vs. `main.tex:806`, `arXiv:2608.19538`) — deterministic statement vs. w.h.p. statement:**
   The displayed statement of Claim 4.1 (lines 771–776) omits the "with high probability" qualifier that appears at the conclusion of its proof (line 806). Deterministically, the inequality fails on the 64-vertex star graph centered at vertex `0` (`Papers.arxiv_2608_19538.claim_coreroute_not_deterministic`), and in any Chung–Lu graph with a core vertex $u$ having positive edge probability to a non-core vertex and edge probabilities strictly below $1$ to other core vertices, the inequality fails with strictly positive probability (`Papers.arxiv_2608_19538.claim_coreroute_pos_fail_prob`). With the intended w.h.p. qualifier from line 806 restored, the statement holds uniformly over all core vertices $u \in S_C$ for every $\beta \in [2, 3)$, proved unconditionally in both the expected-weight volume form (`Papers.arxiv_2608_19538.claim_coreroute_whp_weightVolume`) and the realized-degree volume form (`Papers.arxiv_2608_19538.claim_coreroute_whp_degreeVolume`).

2. **Section 4.1 average-degree bound (`main.tex:744`, `arXiv:2608.19538`):**
   Line 744 writes the average degree of a power-law graph with $\beta > 2$ as $d = \sum_{k=1}^\infty k^{-\beta} < \pi^2 / 6$. For a normalized power-law degree distribution $P(\deg = k) \propto k^{-\beta}$, the expected degree is instead $\sum_{k=1}^\infty k^{1-\beta} / \sum_{k=1}^\infty k^{-\beta}$, which is unbounded as $\beta \to 2^+$ and strictly exceeds $\pi^2 / 6$ (`Papers.arxiv_2608_19538.powerLaw_expectedDegree_unbounded`, `Papers.arxiv_2608_19538.powerLaw_expectedDegree_exceeds_pi_sq_div_six`). The core weight-volume fraction lower bound in lines 741–748 nonetheless holds asymptotically via $W = O(n)$ for $\beta > 2$, formalized cleanly in `Papers.arxiv_2608_19538.core_volume_div_totalWeight_ge`.

3. **Section 4.2 approximation inequalities (`main.tex:826`, `main.tex:839-841`, `arXiv:2608.19538`):**
   Two inequalities in the Section 4.2 derivation of the $\frac{41}{32}$ approximation ratio run in the opposite direction:
   - Line 826 applies $1 - e^{-x} \ge x$ to obtain a conditional probability lower bound $\frac{3d}{4}$; in fact $1 - e^{-x} < x$ for every $x > 0$ (`Papers.arxiv_2608_19538.one_sub_exp_neg_lt`), and $\frac{3d}{4} > 1$ whenever $d > \frac{4}{3}$ (`Papers.arxiv_2608_19538.three_fourths_mul_gt_one`).
   - Lines 839–841 bound $\frac{\mathrm{Vol}(B)}{\mathrm{Vol}(A \cup B)}\left(1 - \frac{\mathrm{Vol}(A)}{\mathrm{Vol}(A \cup B)}\right) \ge \frac{1}{16}$ when $\mathrm{Vol}(A) \ge \frac{3}{4}\mathrm{Vol}(A \cup B)$ and $A \cap B = \emptyset$; in fact this quantity equals $(\mathrm{Vol}(B)/\mathrm{Vol}(A \cup B))^2 \le \frac{1}{16}$ (strictly $< \frac{1}{16}$ when $\mathrm{Vol}(A) > \frac{3}{4}\mathrm{Vol}(A \cup B)$), proved in `Papers.arxiv_2608_19538.pruning_volume_product_le_one_sixteenth` and `Papers.arxiv_2608_19538.pruning_volume_product_lt_one_sixteenth`.

4. **Theorems 1.1 and 1.2 (`\label{theo:main}`, `main.tex:497-499`; `\label{theo:preproc}`, `main.tex:502-504`, `arXiv:2608.19538`):**
   Under the Section 2 Chung–Lu power-law model (`PowerLawSequenceFamily β`, inhabited unconditionally by `Papers.arxiv_2608_19538.canonicalPowerLaw_nonvacuity`, proving unconditionally that `Papers.arxiv_2608_19538.canonicalPowerLawFamily` inhabits `Papers.arxiv_2608_19538.PowerLawSequenceFamily β`—non-decreasing Chung–Lu weights with $w_i \ge 1$, $\max_i w_i^2 \le W$, and exact $\Theta(n x^{1-\beta})$ tail counts on $[1, \sqrt{n}]$—for every $\beta \in [2, 3)$), two obstructions prevent Theorems 1.1 and 1.2 from holding as stated for arbitrary $s, t \in V$:
   - *Disconnectedness:* a weight-$1$ vertex ($s = 0$ in `canonicalPowerLawFamily`, $t \neq s$, $n \ge 4$) is isolated with probability at least $e^{-2}$ (`Papers.arxiv_2608_19538.chungLu_canonical_disconnected_prob_ge`), so no sound algorithm returns an $s$–$t$ path with high probability (`Papers.arxiv_2608_19538.theo_main_disproof_disconnected`, `Papers.arxiv_2608_19538.theo_preproc_disproof_disconnected` for every $\beta \in [2, 3)$).
   - *High-degree core endpoints:* even for connected, non-adjacent vertices $s_n, t_n \in S_C$ with expected degrees $\Theta(\sqrt{n}/\log n)$, both literal Algorithm 1 (`pbsRunDefaultClassical`, which expands $s_n$ and $t_n$ at depth 1) and any vertex-expanding bidirectional search (`BidirectionalExpansion`) incur $\Omega(\sqrt{n}/\log n)$ neighbor inspections with high probability and in expectation, which asymptotically exceeds both $C n^{(1 - 1/\log\log n)/2}$ for every $C > 0$ (`Papers.arxiv_2608_19538.theo_main_disproof_runtime_connected`, `Papers.arxiv_2608_19538.theo_main_disproof_expected_runtime`) and $n^{C/\log\log n}$ for every $C > 0$ (`Papers.arxiv_2608_19538.theo_preproc_disproof_pruning_runtime`). For $\beta \in (2, 5/2)$, the same super-$O(n^{(1 - 1/\log\log n)/2})$ lower bound holds even if only core-incident edges are inspected (`Papers.arxiv_2608_19538.theo_main_disproof_core_oracle_runtime`).
   - *Downstream results not formalized:* the claimed $O(n^{(1 - 1/\log\log n)/2})$ runtime upper bound and $\frac{41}{32}$ multiplicative approximation guarantee of Theorem 1.1 (`main.tex:497-499`, `766`, `844-848`), and the claimed $n^{\Theta(1/\log\log n)}$ query-time upper bound and $\frac{41}{32}$ multiplicative approximation guarantee of Theorem 1.2 (`main.tex:502-504`, `850-853`), which depend on Theorems 1.1–1.2 and Section 4.2.

## Module Structure

| Module | Source Coverage (`main.tex`) | Key Declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_19538.ChungLu` | Section 2 (lines 520–555), Lemma 2.3 | `ChungLuWeights`, `chungLuMeasure`, `lem_set_edge`, `chungLuMeasure_real_no_common_neighbor`, `chungLu_weighted_incident_upper_chernoff`, `chungLu_incident_lower_chernoff`, `chungLu_degree_lower_chernoff`, `chungLu_degree_upper_chernoff` |
| `Papers.arxiv_2608_19538.PowerLaw` | Section 2 (lines 514–542, 558–566, 647–665), Definitions 2.1–2.2 | `IsPowerLawGraph`, `PowerLawSequenceFamily`, `coreGamma`, `coreThreshold`, `weightCore`, `degreeCore`, `canonicalPowerLawFamily`, `canonicalPowerLaw_nonvacuity` |
| `Papers.arxiv_2608_19538.CoreDiameter` | Section 2 (lines 568–578), Lemma 2.4 | `lem_core_card_bounds`, `lem_core_card_exponent`, `lem_core_connected_and_diam` |
| `Papers.arxiv_2608_19538.CoreRoutingClaim` | Section 4.2 (lines 771–807), Claim 4.1 | `expected_coreNeighbors_weightVolume`, `expected_nonCoreNeighbors_weightVolume`, `claim_coreroute_not_deterministic`, `claim_coreroute_pos_fail_prob`, `claim_coreroute_whp_weightVolume`, `claim_coreroute_whp_degreeVolume` |
| `Papers.arxiv_2608_19538.PBSAlgorithm` | Section 3 (lines 696–733), Section 4.1 (lines 741–762), Algorithm 1 | `hqNeighbors`, `lqNeighbors`, `three_fourths_le_degreeVolume_hqNeighbors`, `pbsRun`, `pbsRunDefault`, `pbsRun_isSome_iff_reachable`, `pbsRun_edgeScans_ge_add_degree`, `BidirectionalExpansion.cost_ge_min`, `core_card_le_n_rpow_one_sub_gamma`, `core_volume_div_totalWeight_ge` |
| `Papers.arxiv_2608_19538.Refutations` | Section 1 (lines 497–504), Section 4 (lines 744, 826, 839–841), Theorems 1.1–1.2 | `powerLaw_expectedDegree_exceeds_pi_sq_div_six`, `one_sub_exp_neg_lt`, `pruning_volume_product_le_one_sixteenth`, `theo_main_disproof_disconnected`, `theo_main_disproof_runtime_connected`, `theo_main_disproof_expected_runtime`, `theo_main_disproof_core_oracle_runtime`, `theo_preproc_disproof_disconnected`, `theo_preproc_disproof_pruning_runtime` |
| `Papers.arxiv_2608_19538` | Package root re-export | Re-exports all six submodules above |

## Upstream Libraries Used

- **Mathlib**: `SimpleGraph`, `SimpleGraph.diam`, `SimpleGraph.edist`, `ProbabilityTheory.bernoulliMeasure`, `MeasureTheory.Measure.pi`, `MeasureTheory.integral`, `Real.rpow`, `Real.log`, `Real.exp`, `PSeries`.
- **TauCeti**: `TauCeti.Combinatorics.SimpleGraph.Measurable` (`MeasurableSingletonClass (SimpleGraph V)`).
- **PaperLib**: `PaperLib.Combinatorics.SimpleGraph.MetricBall` (`SimpleGraph.edistSets` used in Lemma 2.3 `lem_set_edge`).
