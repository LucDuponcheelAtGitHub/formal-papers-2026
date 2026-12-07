# Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication (`arXiv:2609.32727v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, structural results, dual representations, perturbation bounds, explicit bias-span bounds, lower-bound constructions, and finite-sample learning guarantees of **Chenyu Lu, Zijun Chen, and Nian Si**, *Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication* (`arXiv:2609.32727v1`).

## Formalization Notes

**Paper**: Chenyu Lu, Zijun Chen, and Nian Si, *Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication*, `arXiv:2609.32727v1` (https://arxiv.org/abs/2609.32727).

None.

## Source & Attribution

- **Title**: *Distributionally Robust Average-Reward Reinforcement Learning: Finite-Sample Guarantees under Weak Communication*
- **Author(s)**: Chenyu Lu, Zijun Chen, Nian Si
- **Copyright**: Copyright © 2026 Chenyu Lu, Zijun Chen, Nian Si (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.32727 (`arXiv:2609.32727v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2609_32727` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture hypotheses:

- **Sections 2–3.1 & Appendix A (`Defs.lean`, `Bellman.lean`, `BasicProperties.lean`, `ConstantGain.lean`, `BellmanVerification.lean`)**: finite tabular MDPs with transition-dependent bounded rewards $r(s, a, s') \in [0, 1]$, history-dependent vs. stationary randomized/deterministic policies, nominal and adversarial weak communication, long-run robust average-reward gains $g_\delta^\pi$ and $g_\delta^*$, SA- and $S$-rectangular KL, $f_k$ ($k > 1$), total-variation, and $\ell$-Wasserstein ($\ell \ge 1$) uncertainty sets, inf-sup constant-gain Bellman existence, Sion minimax exchange, gain uniqueness, support preservation, Propositions 1–2, Bellman verification ($g_\delta^*(s) = g_\delta^*$), and stationary optimal policy existence (Corollary 1).
- **Appendix B (`ConcentrationAndDualKL.lean`, `DualFk.lean`, `DualTVW.lean`)**: generative-model empirical relative-error concentration on $\Omega_{n,\eta}$ via Bennett's inequality (Proposition 3), SA- and $S$-rectangular fixed-policy Bellman dual forms for KL, $f_k$, total-variation, and $\ell$-Wasserstein uncertainty sets (Lemmas 5–12), and the enlarged $\mathcal{A} \times \mathcal{S}$ Kantorovich transport-cost reduction (`prodKantorovichCost_prodActionDist`).
- **Appendices C–E (`BellmanComparison.lean`, `PerturbationKLTVW.lean`, `PerturbationFk.lean`, `PerturbationFkEnvelope.lean`)**: total-variation-to-span pairing bound (Lemma 13), coupled $f_k$-divergence dual interpolation, compact-box reduction, measurable maximizer selection, integral envelope formula, first-order optimality, derivative span bound (Lemmas 14–18), all eight fixed-policy Bellman perturbation corollaries (Corollaries 2–9), and discounted-to-average Bellman comparison bounds (Lemmas 21–26).
- **Section 3.2, Section 4 & Appendices D, F (`SampleComplexity.lean`, `SpanBounds.lean`, `TightnessAndHardMDP.lean`)**: unified empirical discounted Bellman perturbation bounds (Lemmas 19–20), high-probability empirical DR-DMDP value error bound (Lemma 27), simultaneous finite-sample gain-estimation and policy-suboptimality guarantees for Algorithm 1 (`DR-ARL`, Theorem 1), explicit optimal bias-span upper bounds across all eight configurations (Theorem 2), two-state metric span-tightness witnesses (`remark:attained`), sharp exponential divergence bias-span lower bound (Theorem 3), and the three-state weakly communicating non-unichain benchmark MDP family (`def:hard-mdp-family`, illustrated in Figure 1). Empirical simulation plots in Section 4 (`fig:hard-mdp-finite-sample`) and Appendix G (`AdditionalExperiments.tex`) report numerical experiments rather than mathematical theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2609_32727/Defs.lean` | Core MDP carriers, policies, weak communication (`def:weakly-communicating-mdp`, `def:adversary-weakly-communicating`), minimum support (`def:minimum-support`), long-run robust gains, KL / $f_k$ / TV / $W_\ell$ divergences and distances, SA- and $S$-rectangular uncertainty sets (`defn:s_rectangularity`), Assumptions 1–2 (`ass:divergence-uncertainty`, `ass:metric-uncertainty`) |
| `Papers/arxiv_2609_32727/Bellman.lean` | Discounted and average-reward robust Bellman operators (`defn:bellman-operators`), contraction fixed point `optDiscValue`, constant-gain Bellman predicate (`eq:constant-gain-bellman`), generative model, good event (`def:good-event`), and Algorithm 1 (`alg:dr-amdp-reduction`) |
| `Papers/arxiv_2609_32727/BellmanComparison.lean` | Lemma 13 (`lem:tv-span`), Lemma 21 (`lem:discounted-value-span-bound`), and Lemmas 22–26 (`lem:average-operator-comparison`, `lem:iterated-operator-comparison`, `lem:gain-sandwich`, `lem:discounted-average-reward-bridge`, `lem:bellman-comparison`) |
| `Papers/arxiv_2609_32727/BasicProperties.lean` | Lemmas 1–4 (`lem:inf-sup-constant-gain-existence`, `lem:inf-sup-to-optimal-bellman`, `lem:constant-gain-uniqueness`, `prop:adversarial-weak-communication`) |
| `Papers/arxiv_2609_32727/ConstantGain.lean` | Compactness and convexity of local and statewise uncertainty sets; Propositions 1–2 (`prop:divergence-constant-gain`, `prop:metric-constant-gain`) |
| `Papers/arxiv_2609_32727/BellmanVerification.lean` | Trajectory potential telescoping, Bellman optimality verification (`optimalRobustGain_eq_of_isConstantGainSolution`), discounted-drift lower bound, and Corollary 1 (`cor:stationary-average-optimal-policy`) |
| `Papers/arxiv_2609_32727/ConcentrationAndDualKL.lean` | Proposition 3 (`prop:good-event-concentration`) and Lemmas 5–6 (`lem:sa-rec-kl-dual`, `lem:s-rec-kl-dual`) |
| `Papers/arxiv_2609_32727/DualFk.lean` | Lemmas 7–8 (`lem:sa-rec-fk-dual`, `lem:s-rec-fk-dual`) |
| `Papers/arxiv_2609_32727/DualTVW.lean` | Lemmas 9–12 (`lem:sa-rec-tv-dual`, `lem:s-rec-tv-dual`, `lem:sa-rec-wasserstein-dual`, `lem:s-rec-wasserstein-dual`) and product-space Kantorovich reduction (`prodKantorovichCost_prodActionDist`) |
| `Papers/arxiv_2609_32727/PerturbationKLTVW.lean` | Log-MGF perturbation lemma and Corollaries 2–3, 6–9 (`cor:sa-rec-kl-perturbation`, `cor:s-rec-kl-perturbation`, `cor:sa-rec-tv-perturbation`, `cor:s-rec-tv-perturbation`, `cor:sa-rec-wasserstein-perturbation`, `cor:s-rec-wasserstein-perturbation`) |
| `Papers/arxiv_2609_32727/PerturbationFk.lean` | Coupled $f_k$-dual interpolation setup and Lemma 14 (`lem:s-rec-fk-compact-reduction`) |
| `Papers/arxiv_2609_32727/PerturbationFkEnvelope.lean` | Lemmas 15–18 (`lem:s-rec-fk-envelope-conditions`, `lem:s-rec-fk-envelope-theorem`, `lem:s-rec-fk-first-order-condition`, `lem:s-rec-fk-perturbation-derivative-bound`) and Corollaries 4–5 (`cor:sa-rec-fk-perturbation`, `cor:s-rec-fk-perturbation`) |
| `Papers/arxiv_2609_32727/SpanBounds.lean` | Theorem 2 (`thm:divergence-bias-span-bounds`) and its TV, Wasserstein, KL, and $f_k$ specializations |
| `Papers/arxiv_2609_32727/TightnessAndHardMDP.lean` | Metric span-tightness witnesses (`remark:attained`), Theorem 3 (`thm:divergence-bias-span-lower-bound`), and Definition 6 (`def:hard-mdp-family`) |
| `Papers/arxiv_2609_32727/SampleComplexity.lean` | Lemmas 19–20 (`lem:empirical-operator-perturbation`, `lem:empirical-discounted-value-perturbation`), Lemma 27 (`lem:empirical-dr-dmdp-error`), Theorem 1 (`thm:robust-average-reward-error`), and intended-domain joint non-vacuity witness (`nonvacuous_thm_robust_average_reward_error`) |
