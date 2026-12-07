# Collective Deterrence as a Classification Problem (`arXiv:2604.08482`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Torgeir Aambø, *Collective deterrence as a classification problem: Voting rules, deterrence credibility, and escalation risk* (`arXiv:2604.08482`, 2026-04-09). Each item cites the compiled LaTeX source, explains the mathematical discrepancy, and references the corresponding formal counterexample and amended theorem in [`Errata.lean`](Papers/arxiv_2604_08482/Errata.lean) (building on [`Model.lean`](Papers/arxiv_2604_08482/Model.lean), [`RocAnalysis.lean`](Papers/arxiv_2604_08482/RocAnalysis.lean), [`FourMemberComputations.lean`](Papers/arxiv_2604_08482/FourMemberComputations.lean)).

---

### 1. Dictator AUC on Misaligned Environments and Open-Grid Endpoint Truncation

- **Source location**: `tex/3-ROC.tex`, Section 4.3 (`ssec:the-example`, line 111) and Section 4.4 / Table 2 (`table:AUC-statistics`, line 151) in `arXiv:2604.08482` (2026-04-09).
- **Source statement**: Line 111 states that on the misaligned pair $p = [0.50, 0.60, 0.75, 0.90]$, $q = [0.40, 0.30, 0.15, 0.05]$ (pair 7 in Table 1, `table:p-q-vectors`), the dictator scheme $w = [4, 0, 0, 0]$ "has an AUC of under $0.5$, meaning it is essentially worse than random guessing." Table 2 reports dictator minimum AUC `0.426`, mean `0.719`, and maximum `0.903`.
- **Note**: For a dictatorial rule depending solely on member $0$ with positive weight $W$, the score distribution takes two values ($W$ with probability $p_0$ or $q_0$, and $0$ otherwise), so the exact tie-adjusted Mann–Whitney AUC is $(1 + p_0 - q_0)/2$. Because $p_0 > q_0$ holds in every row of `table:p-q-vectors`, the true AUC exceeds $0.5$ in all 14 environments: on pair 7 ($p_0 = 0.50, q_0 = 0.40$) and pair 8 ($p_0 = 0.55, q_0 = 0.45$) it equals $11/20 = 0.55 > 0.5$, and across the 14 rows its minimum is $0.55$, mean is $2199/2800 \approx 0.785$, and maximum is $37/40 = 0.925$.

  The values `0.45` (pair 7) and `0.42625` (pair 8, reported as min `0.426`) arise when evaluating the trapezoidal rule only over thresholds $\tau \in [0, 4]$ (`41` grid points `j/10` for `j = 0, ..., 40`) without appending the terminal ROC point $(0, 0)$ (reached for $\tau > 4$). That omits the terminal triangle $\tfrac{1}{2} R(4) F(4) = \tfrac{1}{2} p_0 q_0$ connecting $(q_0, p_0)$ to $(0, 0)$, producing $0.55 - \tfrac{1}{2}(0.50)(0.40) = 0.45$ on pair 7 and $0.55 - \tfrac{1}{2}(0.55)(0.45) = 0.42625$ on pair 8 (as well as $0.90 - \tfrac{1}{2}(0.85)(0.05) = 0.87875$ on pair 0 instead of $0.90$, and `0.9025` max instead of `0.925`).
- **Formal counterexample & diagnostic (`Errata.lean`)**:
  - `erratum1_dictator_pair7_gt_half`: proves `coalitionAuc` of dictator equals `11 / 20 > 1 / 2` on pairs 7 and 8.
  - `erratum1_dictator_all_pairs_gt_half`: proves `1 / 2 < coalitionAuc` across all 14 environments, with minimum `11 / 20`, mean `2199 / 2800`, and maximum `37 / 40`.
  - `erratum1_openGridTrapz41_diagnosis`: proves `retaliationTrapzArea` on the 41-point `[0, 4]` grid equals `coalitionAuc - (1 / 2) * R(4) * F(4)` for every scheme, giving `9 / 20 = 0.45` on pair 7 and minimum `341 / 800 = 0.42625` on pair 8.
- **Amended statement (`Errata.lean`)**:
  - `erratum1_repaired_single_auc`: proves `coalitionAuc (Pi.single j W) p q = (1 + p j - q j) / 2` and `1 / 2 < coalitionAuc (Pi.single j W) p q ↔ q j < p j` for all `W > 0`.
  - `erratum1_repaired_closedToOpenGrid`: proves exact equality between `retaliationTrapzArea` and `coalitionAuc` for every `CoalitionScheme` when extending the threshold grid to `[0, 4.1]` (`Fin 42`) or adding `(1 / 2) * R(4) * F(4)`.

---

### 2. Table 2 and Table 3 Summary Statistics and Scheme Rankings

- **Source location**: `tex/3-ROC.tex`, Section 4.4 (`table:AUC-statistics`, lines 144–163) and Section 4.5 (`table:J-statistics`, lines 205–262; Remark 4.1, lines 268–270) in `arXiv:2604.08482` (2026-04-09).
- **Source statement**:
  - `table:AUC-statistics` reports Unbiased mean AUC `0.932` (min `0.606`, max `0.998`), Technology `0.931`, Geographical max `0.988`, and Two-bloc `0.929`, stating on line 163: *"The best performer is the unbiased weight scheme. It has the highest mean AUC, as well as the highest minimum AUC, and the highest maximum AUC."*
  - `table:J-statistics` reports Unbiased mean Youden's $J$ `0.807`, Technology `0.802`, and Two-bloc `0.807`, stating on line 262: *"the unbiased scheme and the two-bloc scheme performs the best overall, followed closely again by the technology scheme."*
- **Note**: Evaluating the exact distributions over the 14 `(p, q)` pairs in `table:p-q-vectors` shows that both `technology` and `twoBloc` strictly outperform `unbiased` on mean AUC (under both exact tie-adjusted Mann–Whitney `coalitionAuc` and the 41-point open-grid trapezoidal AUC) and on mean maximum Youden's $J$ (`youdenJMax`), and that `geographical` achieves max AUC $\approx 0.996 > 0.988$:

| Scheme | Source AUC (Mean / Min / Max) | Exact `coalitionAuc` (Mean / Min / Max) | Open-Grid 41 `Trapz` (Mean / Min / Max) | Source Youden's $J$ (Mean / Min / Max) | Exact `youdenJMax` (Mean / Min / Max) |
|:--- |:---: |:---: |:---: |:---: |:---: |
| Unbiased | 0.932 / 0.606 / 0.998 | 0.925 / 0.608 / 0.998 | 0.925 / 0.606 / 0.998 | 0.807 / 0.150 / 0.974 | 0.756 / 0.150 / 0.974 |
| Dictator | 0.719 / 0.426 / 0.903 | 0.785 / 0.550 / 0.925 | 0.734 / 0.426 / 0.903 | 0.566 / 0.100 / 0.850 | 0.571 / 0.100 / 0.850 |
| Veto | 0.902 / 0.594 / 0.991 | 0.901 / 0.596 / 0.991 | 0.900 / 0.594 / 0.991 | 0.705 / 0.125 / 0.934 | 0.707 / 0.125 / 0.934 |
| Technology | 0.931 / 0.606 / 0.998 | **0.927** / 0.608 / 0.998 | **0.927** / 0.606 / 0.998 | 0.802 / 0.150 / 0.974 | **0.771** / 0.150 / 0.974 |
| Frontline | 0.922 / 0.602 / 0.996 | 0.919 / 0.604 / 0.996 | 0.919 / 0.602 / 0.996 | 0.757 / 0.149 / 0.934 | 0.714 / 0.150 / 0.934 |
| Geographical | 0.914 / 0.600 / 0.988 | 0.912 / 0.602 / **0.996** | 0.912 / 0.600 / **0.996** | 0.760 / 0.149 / 0.946 | 0.727 / 0.150 / 0.946 |
| Two-bloc | 0.929 / 0.606 / 0.998 | **0.925** / 0.608 / 0.998 | **0.925** / 0.606 / 0.998 | 0.807 / 0.150 / 0.974 | **0.766** / 0.150 / 0.974 |

  *(More precisely: mean `coalitionAuc` is `0.924881` for `unbiased`, `0.924974` for `twoBloc`, and `0.926764` for `technology`; mean `youdenJMax` is `0.755764` for `unbiased`, `0.765764` for `twoBloc`, and `0.770632` for `technology`.)*

  **Note on Remark 4.1 (Section 4.5, `3-ROC.tex`, lines 268–270)**: On the unrestricted curve-level and threshold-optimized averages across Table 1 (`meanAucR`, `meanTrapz41R`, and `meanYoudenJMaxR`), `technology` strictly outperforms `unbiased`. However, when restricting to the shared discrete integer majority threshold $\tau = 2$ discussed in Section 4.5 and Remark 4.1, `unbiased` strictly outperforms `technology` on the 14-environment average (`meanYoudenJAtIntR_technology_lt_unbiased_two`: $0.7239 < 0.7558$, whereas `youdenJ_pair4_unbiased_lt_technology` confirms `technology` beats `unbiased` at $\tau = 2$ on aligned pair 4).
- **Formal counterexamples & amended bounds (`Errata.lean`, `FourMemberComputations.lean`, & `FourMemberExample.lean`)**:
  - `erratum2_technology_beats_unbiased_auc` and `erratum2_technology_beats_unbiased_trapz41`: prove `unbiased < twoBloc < technology` on 14-environment mean `coalitionAuc` and 41-point `retaliationTrapzArea`.
  - `erratum2_technology_and_twoBloc_beat_unbiased_youdenJ`: proves `unbiased < twoBloc < technology` on 14-environment mean `youdenJMax`.
  - `erratum2_geographical_max_gt_995`: proves `0.995 < coalitionAuc` and `0.995 < retaliationTrapzArea` for `geographical` on pair 0 (above `0.988`).
  - `erratum2_repaired_auc_and_youden_bounds` (lifting `auc_summary_intervals`, `trapz41_summary_intervals`, and `youdenJMax_summary_intervals`): establishes verified 3-decimal `[a/1000, b/1000]` intervals for all 7 schemes.

---

### 3. Equilibrium Classification in Remark 3.3 (Separating vs. Pooling)

- **Source location**: `tex/2-model.tex`, Section 3.5 ("Attack conditions"), Remark 3.3 (lines 120–122) in `arXiv:2604.08482` (2026-04-09).
- **Source statement**: Remark 3.3 states: *"these two strategies and beliefs constitute the perfect Bayesian equilibria for this simplified game. Due to the simple nature, both are separating equilibria. They are also the only possible ones, and thus yields a full classification."*
- **Note**: In the two-regime attack condition preceding Remark 3.3, type $T = 0$ strictly prefers not attacking (`-c_0 < 0`), while type $T = 1$ attacks when $R(\tau) < B/(B+C)$ and is deterred when $R(\tau) > B/(B+C)$. Thus:
  - When $R(\tau) < B/(B+C)$, type $T = 1$ attacks and type $T = 0$ does not, which is indeed a **separating** equilibrium.
  - When $R(\tau) > B/(B+C)$, *neither* adversary type attacks (`strat = fun _ ↦ false`), which is a **pooling** equilibrium rather than a separating equilibrium.
  - At the knife-edge equality $R(\tau) = B/(B+C)$, type $T = 1$ is indifferent while $T = 0$ does not attack, yielding two equilibria: one pooling (`fun _ ↦ false`) and one separating (`id`).
- **Formal counterexample & amended theorem (`Errata.lean` & `Model.lean`)**:
  - `erratum3_pooling_counterexample` and `erratum3_fourMember_majority_pooling`: prove that whenever `deterrenceThreshold B C < R` (instantiated concretely on the four-member majority coalition for pair 0 at threshold `2` with `B = C = c₀ = 1`, where `R = 158083 / 160000 > 1 / 2`), an equilibrium exists (`fun _ ↦ false`), every equilibrium pools both types, and no separating equilibrium exists.
  - `erratum3_repaired_equilibrium_trichotomy`: establishes the complete three-case classification across `R < B / (B + C)`, `B / (B + C) < R`, and `R = B / (B + C)`.

## Source & Attribution

- **Title**: *Collective deterrence as a classification problem: Voting rules, deterrence credibility, and escalation risk*
- **Author(s)**: Torgeir Aambø
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2604.08482 (`arXiv:2604.08482v1`, 2026-04-09); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory formalizes the mathematical framework and numerical analysis of Torgeir Aambø's preprint (`arXiv:2604.08482`, 2026-04-09) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no unproved external axioms.

The formalization covers Sections 2–5 of the compiled source:
1. **Collective deterrence model (Sections 2–3)**: Social choice functions (`Section 2.2`, `sec:social-choice-functions`: `majorityRule`, `consensusRule`, `qualifiedMajorityRule`, `supermajorityRule`, `dictatorRule`) and their exact reductions to `weightedThresholdRule` (`Section 3.2`, `ssec:weighted-threshold-functions`), the Bayesian signalling probability space (`Section 3.1`: `deterrenceJointMeasure`, `lawGivenAttack`, `lawGivenPeace`) with independent Bernoulli member votes, retaliation credibility `retaliationProb`, escalation risk `escalationRisk`, Poisson–binomial and binomial/regularized-incomplete-beta closed forms (`Section 3.3`, `ex:binomial`), adversary expected payoff, `deterrenceThreshold = B / (B + C)`, and best-response equilibrium classifications (`Sections 3.4–3.5`, `Remark 3.3`).
2. **ROC analysis, AUC, Youden's $J$, and Condorcet's Jury Theorem (Sections 4.1–4.2, 4.5)**: Pushforward score laws `scoreLawGivenAttack` and `scoreLawGivenPeace`, ROC space trajectories `rocPoint` and distance to `(0, 1)`, `coalitionAuc` via distributional Mann–Whitney AUC, exact equivalence with trapezoidal ROC integration on half-open covering grids (`retaliationTrapzArea_eq_coalitionAuc`), the exact terminal-triangle defect `(1/2) * R(t_m) * F(t_m)` on closed intervals (`retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint`), global maximizers of Youden's `J` statistic (`exists_isMax_youdenJ`), and non-asymptotic Hoeffding bounds plus asymptotic convergence to `(0, 1)` for majority-rule coalitions (`CondorcetJuryTheorem`).
3. **Four-member coalition computations and conclusions (Sections 4.3–4.5, Section 5)**: Exact rational and verified linear-time bucket evaluators across all 7 voting weight schemes (`CoalitionScheme`) and 14 `(p, q)` probability environments (`table1PQ`), exact summary statistics (`meanAucR`, `minAucR`, `maxAucR`, `meanTrapz41R`, `meanYoudenJMaxR`), single-environment comparisons (`Section 4.3`: Pairs 0, 2, 4, 7), discrete integer-threshold optimality (`Section 4.5` & `Remark 4.1`: `meanYoudenJAtIntR`, `youdenJ_unbiased_two_eq_youdenJMax`, `youdenJ_pair4_unbiased_lt_technology`, `meanYoudenJAtIntR_technology_lt_unbiased_two`), `Section 5` 13-environment majority-rule deterrence averages (`avgRetaliation13`, `avgEscalation13`), the payoff threshold `0.92 <= B / (B + C) <-> 11.5 * C <= B`, and a joint non-vacuity witness (`joint_model_nonvacuous`).

**Scope boundary for Table 3 (`table:J-statistics`, Column 5 `Mean τ*`)**: Because Youden's $J$ is piecewise constant between finite subset-weight jumps, the continuous maximizer $\arg\max_\tau J(\tau)$ is an interval plateau whose empirical point summary (`Mean τ*`) depends on the preprint's unspecified 40–50-point sampling grid and tie-breaking rule. Accordingly, Column 5 (`Mean τ*`) is left out of scope, whereas all exact maxima `youdenJMax` and the discretized integer-threshold results (`τ* = 2` vs `τ* = 1`, including `Remark 4.1`) are formalized on `{1, 2, 3, 4}`.

Three discrepancies between the compiled LaTeX source and the exact mathematical quantities—covering dictator AUC on misaligned environments (`Section 4.3`, `Table 2`), Table 2/Table 3 summary values and scheme rankings (`Sections 4.4–4.5` and `Remark 4.1` context), and the pooling/separating distinction in `Remark 3.3` (`Section 3.5`)—are documented in `## Formalization Notes` and proved with formal counterexamples and adjusted formulations in [`Errata.lean`](Papers/arxiv_2604_08482/Errata.lean).

## Section-to-Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.2 (`tex/2-model.tex`): Social choice functions | [`Model.lean`](Papers/arxiv_2604_08482/Model.lean) | `majorityRule`, `consensusRule`, `qualifiedMajorityRule`, `supermajorityRule`, `dictatorRule`, rule-reduction theorems |
| Sections 3.1–3.3 (`tex/2-model.tex`): Weighted thresholds, signalling & binomial example | [`Model.lean`](Papers/arxiv_2604_08482/Model.lean) | `weightedScore`, `weightedThresholdRule`, `lawGivenAttack`, `lawGivenPeace`, `deterrenceJointMeasure`, `retaliationProb`, `escalationRisk`, `retaliationProb_const_one`, `escalationRisk_const_one` |
| Sections 3.4–3.5 (`tex/2-model.tex`): Payoffs, attack conditions & equilibria | [`Model.lean`](Papers/arxiv_2604_08482/Model.lean) | `attackExpectedPayoff`, `deterrenceThreshold`, `attackExpectedPayoff_pos_iff`, `deterrenceThreshold_anti_cost`, `IsDeterrenceEquilibrium`, `isDeterrenceEquilibrium_separating_iff`, `isDeterrenceEquilibrium_pooling_iff` |
| Sections 4.1–4.2, 4.5 (`tex/3-ROC.tex`): ROC curves, AUC, trapezoidal area, Youden's $J$ & Condorcet | [`RocAnalysis.lean`](Papers/arxiv_2604_08482/RocAnalysis.lean) | `scoreLawGivenAttack`, `rocPoint`, `coalitionAuc`, `retaliationTrapzArea_eq_coalitionAuc`, `retaliationTrapzArea_eq_coalitionAuc_sub_rightEndpoint`, `coalitionAuc_single`, `youdenJMax`, `exists_isMax_youdenJ`, `escalationRisk_majority_le_exp`, `tendsto_coalitionAuc_majority_one` |
| Sections 4.3–4.5 (`tex/3-ROC.tex`): Exact rational & fast integer evaluators | [`FourMemberEvaluators.lean`](Papers/arxiv_2604_08482/FourMemberEvaluators.lean) | `CoalitionScheme`, `table1PQ`, `retaliationProbQ`, `weightedScoreAucQ`, `youdenJQ`, `youdenJMaxQ`, `openGridTrapz41Q`, `fastStats`, `fastStats_eq` |
| Sections 4.3–4.5, Section 5 (`tex/3-ROC.tex`, `tex/4-conclusions.tex`): Summary tables, integer thresholds & baseline identities | [`FourMemberComputations.lean`](Papers/arxiv_2604_08482/FourMemberComputations.lean) | `meanAucQ_eq`, `meanTrapz41Q_eq`, `meanYoudenJMaxQ_eq`, `auc_summary_intervals`, `youdenJMax_summary_intervals`, `meanYoudenJAtIntQ_eq`, `meanYoudenJAtIntQ_lt_two`, `meanYoudenJAtIntQ_veto_lt_one`, `avgRetaliation13Q_eq`, `avgEscalation13Q_eq` |
| Sections 4.3–4.5, Section 5 (`tex/3-ROC.tex`, `tex/4-conclusions.tex`): Real bridges, Pair 0/2/4/7 comparisons, Remark 4.1 & conclusions | [`FourMemberExample.lean`](Papers/arxiv_2604_08482/FourMemberExample.lean) | `schemeWeightsR`, `coalitionAuc_pair0_sym_eq`, `coalitionAuc_pair0_le_unbiased`, `coalitionAuc_pair2_gt_half`, `coalitionAuc_pair4_lt_geographical`, `coalitionAuc_pair7_lt_unbiased`, `meanYoudenJAtIntR`, `meanYoudenJAtIntR_technology_lt_unbiased_two`, `youdenJ_unbiased_two_eq_youdenJMax`, `youdenJ_pair4_unbiased_lt_technology`, `avgRetaliation13_mem_Icc`, `ninetyTwoPercent_le_deterrenceThreshold_iff`, `joint_model_nonvacuous` |
| Sections 3.5, 4.3–4.5 (`tex/2-model.tex`, `tex/3-ROC.tex`): Formal formalization notes counterexamples & repairs | [`Errata.lean`](Papers/arxiv_2604_08482/Errata.lean) | `erratum1_dictator_pair7_gt_half`, `erratum1_openGridTrapz41_diagnosis`, `erratum2_technology_beats_unbiased_auc`, `erratum2_technology_and_twoBloc_beat_unbiased_youdenJ`, `erratum3_pooling_counterexample`, `erratum3_repaired_equilibrium_trichotomy` |
