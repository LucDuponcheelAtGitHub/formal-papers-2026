# Diameter-Free Distributed Frequency Control for Graph Coloring in the `CONGEST` Model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional, `sorry`-free Lean 4 (`v4.36.0`) formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Amit Nir and David Peleg, *"Diameter-Free Distributed Frequency Control for Graph Coloring in the CONGEST Model"* (`arXiv:2608.02920v1`).

Every compiled definition, fact, lemma, remark, theorem, and corollary in `main.tex`—including complete unconditional proofs of both cited external concentration/sampling pillars (Paulin 2014 Corollary 3.2 and Feng–Hayes–Yin 2018 Lazy Local Metropolis rapid mixing)—is formalized inside `namespace Papers.arxiv_2608_02920` over canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers.

## Source & Attribution

- **Title**: *Diameter-Free Distributed Frequency Control for Graph Coloring in the CONGEST Model*
- **Author(s)**: Amit Nir, David Peleg
- **Copyright**: Copyright © 2026 Amit Nir, David Peleg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.02920v1 (`arXiv:2608.02920v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Architecture

All declarations live inside `namespace Papers.arxiv_2608_02920` and are re-exported by `Papers/arxiv_2608_02920.lean`. Both distributed procedures are formalized as genuine synchronous randomized `CONGEST` protocols (`CongestProtocol`) with explicit injective bit-string encodings, local neighborhood-only update rules, exact per-edge message bit bounds (`≤ 2 ⌈lg χ⌉ + 1` for `Sampler_Balance`, `≤ ⌈lg χ⌉ + 1` for `Slack_Greedy`), and exact distributional equivalence to their underlying Markov chains.

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2608_02920.Defs` | Graph/coloring notation, equitable/additive/relative/upper balance predicates, partial colorings, injective bit encodings, and the synchronous randomized `CONGEST` model. |
| `Papers.arxiv_2608_02920.ProbTools` | Finite `PMF` expectations, total-variation event comparison (**Fact 2.1**, Eq. 1), and adaptive Bernoulli MGF & Bernstein–Chernoff bounds (**Fact 2.3**, Eqs. 6–7). |
| `Papers.arxiv_2608_02920.Dobrushin` | Dobrushin interdependence matrices, `⋆`-self-bounding functions, and an unconditional proof of Paulin's concentration inequality (**Fact 2.2**, Eqs. 4–5) via Glauber dynamics and exchangeable-pair Stein inequalities. |
| `Papers.arxiv_2608_02920.LocalMetropolis` | Lazy Local Metropolis transition chain (Eqs. 8–9), `CONGEST` round implementation, properness preservation, reversibility, and stationarity of `π_χ`. |
| `Papers.arxiv_2608_02920.LocalMetropolisMixing` | Complete unconditional Hamming path-coupling proof of Lazy Local Metropolis rapid mixing for `χ ≥ (2 + δ) Δ` (**Fact 3.1**). |
| `Papers.arxiv_2608_02920.SamplerBalance` | Algorithm 1 (`Sampler_Balance`), uniform color-frequency concentration (**Lemma 3.2**, Eqs. 11–12), explicit/asymptotic/relative guarantees (**Theorem 3.3**, Eqs. 15–17), and **Theorem A**. |
| `Papers.arxiv_2608_02920.SlackGreedy` | Algorithm 2 (`Slack_Greedy`) as a `2T`-round `CONGEST` protocol, available-palette lower bound (Eq. 21), one-iteration progress & properness (**Lemma 4.1**), and termination (**Corollary 4.2**). |
| `Papers.arxiv_2608_02920.SlackGreedyFrequency` | Lexicographic `nT`-trial `seqProcess` equivalence, deterministic proposal dominance, simultaneous frequency cap (**Lemma 4.3**, Eqs. 23–24), and expected proposal load (**Remark 4.4**). |
| `Papers.arxiv_2608_02920.SlackGreedyResults` | Rejection-sampling sequential work bound, general `Slack_Greedy` guarantee (**Theorem 4.5**), palette-permutation symmetry & uniform expected frequency (**Remark 4.6**), fractional/near-exact/sublogarithmic endpoints (**Corollaries 4.7–4.9**), and **Theorem B**. |
| `Papers.arxiv_2608_02920.Witnesses` | Concrete non-degenerate intended-domain joint non-vacuity witnesses (`K₃` and perfect matchings `matchingGraph k`) for all main theorems, including explicit discharge of Eq. (17). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2608_02920`) |
| :--- | :--- |
| §1.1 Balance definitions (`equitable`, `B`-additive, `η`-relative, `F`-upper) | `IsEquitableColoring`, `IsAdditivelyBalanced`, `IsRelativelyBalanced`, `IsUpperBalanced` |
| §1.2 Synchronous `CONGEST` model | `CongestRound`, `CongestProtocol`, `CongestProtocol.HasBandwidthLe` |
| **Theorem A** (§1.3) | `thmA_sampler_balance` |
| **Theorem B** (§1.3) | `thmB_slack_greedy` |
| Eq. (1) & **Fact 2.1** | `tvd_eq_sup_event`, `event_comparison` |
| **Fact 2.2** (Eqs. 4–5) | `paulin_self_bounding_upper`, `paulin_self_bounding_lower` |
| **Fact 2.3** (Eqs. 6–7) | `adaptive_bernoulli_mgf`, `adaptive_bernoulli_bernstein`, `seqProcess_adaptive_bernoulli_mgf`, `seqProcess_adaptive_bernoulli_bernstein` |
| **Fact 3.1** | `distributed_coloring_sampler`, `llmCongestRound`, `llmCongestRound_step_eq` |
| Algorithm 1 (`Sampler_Balance`, §3.2) | `samplerBalanceProtocol`, `samplerBalanceProtocol_hasBandwidthLe` |
| **Lemma 3.2** (Eqs. 11–12) | `uniform_color_frequency_upper`, `uniform_color_frequency_lower` |
| **Theorem 3.3** (parts (a)–(b), Eqs. 15–17) | `sampler_balance_explicit`, `sampler_balance_asymptotic_bound`, `sampler_balance_relative`, `sampler_balance_congest_complexity` |
| Algorithm 2 (`Slack_Greedy`, §4.1) | `slackGreedyProtocol`, `slackGreedyProtocol_hasBandwidthLe`, `slackGreedyProtocol_run_eq` |
| **Lemma 4.1** | `isProperPartialColoring_slackGreedyAccept`, `slack_greedy_progress` |
| **Corollary 4.2** | `slack_greedy_uncolored_prob_le`, `slack_greedy_termination` |
| **Lemma 4.3** (Eqs. 23–24) | `partialColorFreq_le_slackProposalCount`, `slack_greedy_frequency` |
| **Remark 4.4** | `slack_greedy_expected_proposals_le` |
| **Theorem 4.5** | `rejection_sampling_expected_draws_le`, `sum_rejection_sampling_work_eq`, `slack_greedy_main` |
| **Remark 4.6** | `slack_greedy_perm_invariant`, `slack_greedy_expected_frequency_eq`, `slack_greedy_expected_frequency_ge` |
| **Corollary 4.7** | `slack_greedy_fractional` |
| **Corollary 4.8** | `slack_greedy_near_exact` |
| **Corollary 4.9** | `slack_greedy_sublog` |
