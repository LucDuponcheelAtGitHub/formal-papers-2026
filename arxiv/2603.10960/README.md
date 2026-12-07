# Lean 4 Formalization of `arXiv:2603.10960v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of **Ranking Reasoning LLMs under Test-Time Scaling** (`arXiv:2603.10960v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

This section documents the `Bayes_U@N` smoothing rate and $MN \to \infty$ convergence discrepancy in Appendix C (`appendix/gold_standard.tex:40, 312`).

All discrepancies below refer to the compiled source of `arXiv:2603.10960v1` (Mohsen Hariri, Michael Hinczewski, Jing Ma, and Vipin Chaudhary, ACL 2026) and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Rate of `Bayes_U@N` vs. `avg@N` Difference and `MN → ∞` Convergence (`appendix/gold_standard.tex:40, 312`)

### Compiled Source Statements

1. `appendix/gold_standard.tex:40` (Appendix C, asymptotic limits of average accuracy and Bradley–Terry):
   > "Likewise, $\mathrm{Bayes}_{\mathcal{U}}@N$ converges to the same $p_\ell$; for binary outcomes it differs from $\widehat{p}^{\text{avg}}_\ell$ only by $O((MN)^{-1})$ smoothing."
2. `appendix/gold_standard.tex:312` (Appendix C, gold-standard convergence discussion):
   > "Under i.i.d. sampling of $(m,n)$ pairs, $\mathrm{Bayes}_{\mathcal{U}}@N$ converges to $p_\ell$ as $MN\to\infty$, making it a natural "infinite-budget" reference for accuracy-based evaluation."

### Note

With a uniform $\mathrm{Beta}(1,1)$ prior placed independently on each question $m \in \{1,\dots,M\}$, the binary posterior mean `bayesUniformBinary R l` equals
$$\frac{S_\ell + M}{M(N + 2)} = \frac{N\,\widehat{p}^{\text{avg}}_\ell + 1}{N + 2},$$
so its exact difference from `meanAccuracy R l` ($\widehat{p}^{\text{avg}}_\ell$) for every $M > 0$ is
$$\mathrm{Bayes}_{\mathcal{U}}@N_\ell(R) - \widehat{p}^{\text{avg}}_\ell(R) = \frac{1 - 2\,\widehat{p}^{\text{avg}}_\ell(R)}{N + 2}$$
(proved in [`bayesUniformBinary_sub_meanAccuracy`](Papers/arxiv_2603_10960/Replication.lean)). Notice that $M$ cancels completely: the smoothing difference is $\Theta(N^{-1})$, not $O((MN)^{-1})$. Consequently, if $N$ is held fixed (for example $N = 1$) while $M \to \infty$, `bayesUniformBinary` does not converge to `meanAccuracy` or $p_\ell$ whenever $p_\ell \neq \frac{1}{2}$ (e.g., at $p_\ell = 1$ with $N = 1$, $\mathrm{Bayes}_{\mathcal{U}}@1 = \frac{2}{3} \neq 1$).

### Formalized Counterexamples & Adjusted formulation

All claims are formalized under standard Lean axioms across [`Replication.lean`](Papers/arxiv_2603_10960/Replication.lean) and [`Asymptotics.lean`](Papers/arxiv_2603_10960/Asymptotics.lean):

- **Exact gap and uniform bound**:
  - `Papers.arxiv_2603_10960.bayesUniformBinary_sub_meanAccuracy`: exact identity `(1 - 2 * meanAccuracy R l) / ((N : ℝ) + 2)` for `0 < M`.
  - `Papers.arxiv_2603_10960.abs_bayesUniformBinary_sub_meanAccuracy_le`: uniform bound `|bayesUniformBinary R l - meanAccuracy R l| ≤ 1 / ((N : ℝ) + 2)` for all `M, N`.
- **Deterministic counterexamples (`allTrueTensor 1 M 1`)**:
  - `Papers.arxiv_2603_10960.abs_bayesUniformBinary_sub_meanAccuracy_allTrueTensor_one`: at `N = 1`, the gap equals `1 / 3` for every `M ≥ 1`.
  - `Papers.arxiv_2603_10960.not_exists_inv_MN_gap_bound`: proves `¬ ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M → |bayesUniformBinary (allTrueTensor 1 M 1) 0 - meanAccuracy (allTrueTensor 1 M 1) 0| ≤ C / ((M : ℝ) * 1)`, giving a counterexample to the $O((MN)^{-1})$ bound.
  - `Papers.arxiv_2603_10960.not_tendsto_bayesUniformBinary_allTrueTensor`: proves `¬ Tendsto (fun M ↦ bayesUniformBinary (allTrueTensor 1 M 1) 0) atTop (𝓝 1)` since the sequence is identically `2 / 3` for `M ≥ 1`.
- **Stochastic i.i.d. counterexample**:
  - `Papers.arxiv_2603_10960.not_tendsto_ae_bayesUniformBinary_one_trial`: constructs a genuine probability measure (`Measure.dirac ()` on `Unit`) and measurable i.i.d. process `X t ω 0 = true` satisfying `popAccuracy μ (X 0) 0 = 1`, where `bayesUniformBinary (tensorOfStream M 1 X ω) 0 = 2 / 3` for every `M ≥ 1` and a.s. convergence to `popAccuracy` as `M → ∞` fails.
- **Adjusted formulation and preservation of downstream claims**:
  - `Papers.arxiv_2603_10960.tendsto_ae_bayesUniformBinary_of_stream`: under i.i.d. sampling, `bayesUniformBinary` converges almost surely to `popAccuracy` along any sequence `(M k, N k)` with `M k > 0` eventually and `N k → ∞` (which matches the large-trial setting $N = 80$ used in the paper's gold-standard definition).
  - Order equivalence with `meanAccuracy` (`bayesUniformBinary_lt_iff_meanAccuracy_lt`, `bayesUniformBinary_le_iff_meanAccuracy_le`, `kendallTauB_bayesUniformBinary_meanAccuracy`) holds unconditionally for every `M > 0` and `N ≥ 0`, so every finite-$N$ and asymptotic ordinal conclusion in the paper remains valid.

## Source & Attribution

- **Title**: *Ranking Reasoning LLMs under Test-Time Scaling*
- **Author(s)**: Mohsen Hariri, Michael Hinczewski, Jing Ma, Vipin Chaudhary
- **Copyright**: Copyright © 2026 Mohsen Hariri, Michael Hinczewski, Jing Ma, Vipin Chaudhary (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.10960 (`arXiv:2603.10960v1`); The 64th Annual Meeting of the Association for Computational Linguistics (ACL), 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

- **Axiom profile**: All modules in `Papers.arxiv_2603_10960` and the supporting library module `PaperLib.Statistics.PairedComparison.BradleyTerry` compile strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical theory formalized**:
  - All binary and categorical response-tensor representations, pointwise metrics (`avg@N`, inverse-difficulty weighting), `Pass@k` / `Pass-hat@k` / `G-Pass@k` / `mG-Pass@k`, Bayesian metrics (`Bayes@N`, `Bayes_U@N`, `Bayes_{R_0}@N`, quantile LCBs), voting rules, paired-comparison models (Bradley–Terry, Davidson, Rao–Kupper), sequential ratings (Elo, Glicko), Luce setwise models (Plackett–Luce MM, Davidson–Luce), IRT (Rasch/1PL/2PL/3PL/dynamic), graph/spectral/seriation/HodgeRank operators, and Kendall's $\tau_b$ (`main/method.tex`, `appendix/notations.tex`, `appendix/cat.tex` §A.1, `appendix/experiment_setup.tex` §A.4, `appendix/scorio.tex`).
  - Structural identities ($W_{ij} + W_{ji} + T_{ij} = MN$, $W_{ij} - W_{ji} = S_i - S_j$), unconditional order equivalence between `Bayes_U@N` and `avg@N`, `N = 1` equivalence of Borda/Copeland and mean accuracy, `G-Pass@k` endpoint/monotonicity identities, shift invariance of Rasch likelihoods, stochasticity of spectral transition matrices, and equivalence between count-based and signed-pair Kendall's $\tau_b$.
  - The complete Bradley–Terry–Zermelo–Ford maximum-likelihood theory (strict convexity on the centered gauge subspace, cut-expansion coercivity, existence/uniqueness under strong connectivity, anchor normalization, and M-estimator consistency) in [`BradleyTerry.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Estimation/PairedComparison/BradleyTerry.lean).
  - The explicit `L = 3, M = 8, N = 1` counterexample (`avg@N` and `Bayes_U@N` strictly rank `0 > 1 > 2`, while Bradley–Terry ML strictly ranks `1 > 0 > 2` with Kendall's $\tau_b = 1/3$), both deterministic question/trial replication invariances, strong-law asymptotics (`meanAccuracy`, pairwise win frequencies, centered BT-ML consistency), and an explicit `Measure.infinitePi` i.i.d. stochastic disagreement witness (`appendix/gold_standard.tex`).
  - Exact combinatorial count `6434` of `L = 3, N = 1, 1 ≤ M ≤ 7` question-permutation equivalence classes (`sum_choose_seven_Icc`) together with an algebraic proof of the $M \ge 8$ minimality proposition (`eight_le_of_stronglyConnected_btMLE_disagree`, `eight_le_of_kendallTauB_lt_one`; proved algebraically via detailed-balance cubic-to-quadratic reduction rather than external brute-force enumeration).
- **Formalization note repaired (`## Formalization Notes`)**: `appendix/gold_standard.tex` (lines 40 and 312) states that binary `Bayes_U@N` differs from `avg@N` by $O((MN)^{-1})$ smoothing and converges to $p_\ell$ as $MN \to \infty$. The exact difference is $\Theta(N^{-1})$ independently of $M$, which is refuted at $N = 1$ by deterministic (`not_exists_inv_MN_gap_bound`, `not_tendsto_bayesUniformBinary_allTrueTensor`) and stochastic (`not_tendsto_ae_bayesUniformBinary_one_trial`) counterexamples and amended under $M_k > 0$ eventually and $N_k \to \infty$ (`tendsto_ae_bayesUniformBinary_of_stream`).
- **Empirical / algorithmic scope**: Empirical LLM benchmark evaluations and tables (`main/experiments.tex`, `appendix/accuracy.tex`, `appendix/stability_one.tex`, `appendix/priors.tex`, `appendix/cat.tex` §§A.2–A.6, `Tables/*.tex`) and iterative numerical solver implementations (L-BFGS optimization loops, MCMC/Thompson Monte Carlo sampling, TrueSkill updates, MILP Kemeny–Young execution) are outside theorem-proving scope; their mathematical objectives, likelihoods, and fixed-point characterizations are formalized directly.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2603_10960.lean`](Papers/arxiv_2603_10960/) | Top-level re-export umbrella for the paper formalization |
| [`Defs.lean`](Papers/arxiv_2603_10960/Defs.lean) | Response tensors, pointwise/pairwise/setwise maps, `Pass@k` family, `Bayes@N`, voting quantities, Kendall's $\tau_b$ counts |
| [`Methods.lean`](Papers/arxiv_2603_10960/Methods.lean) | Voting, Bayesian, Davidson/Rao–Kupper, Elo/Glicko, Luce/MM, IRT (1PL/2PL/3PL/dynamic), spectral/Hodge/seriation definitions |
| [`Identities.lean`](Papers/arxiv_2603_10960/Identities.lean) | Structural identities, `Bayes_U@N` vs. `avg@N` order equivalence, `N = 1` Borda/Copeland reductions, stochasticity, $\tau_b$ count identity |
| [`Counterexample.lean`](Papers/arxiv_2603_10960/Counterexample.lean) | Explicit `3 × 8 × 1` counterexample tensor, cubic root `bStar ∈ (4, 5)`, strict `1 > 0 > 2` BT-ML ranking, `τ_b = 1/3` |
| [`Minimality.lean`](Papers/arxiv_2603_10960/Minimality.lean) | Question-permutation quotient bijection, `6434` multichoose count, and algebraic `M ≥ 8` minimality theorem |
| [`Replication.lean`](Papers/arxiv_2603_10960/Replication.lean) | Deterministic question/trial replication invariance and deterministic `Bayes_U@N` smoothing-rate refutation |
| [`Asymptotics.lean`](Papers/arxiv_2603_10960/Asymptotics.lean) | I.i.d. SLLN limits, BT-ML consistency, repaired `N → ∞` `Bayes_U@N` convergence, stochastic counterexample & `Measure.infinitePi` disagreement |
| [`BradleyTerry.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/Estimation/PairedComparison/BradleyTerry.lean) | Shared library module: Zermelo–Ford Bradley–Terry strict convexity, cut-expansion coercivity, unique MLE, M-estimator consistency |
