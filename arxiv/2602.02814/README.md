# Sub-optimality Bounds for Certainty Equivalent Policies in Partially Observed Systems (`arXiv:2602.02814`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, and Yi Ouyang, *"Sub-optimality bounds for certainty equivalent policies in partially observed systems"* (`arXiv:2602.02814v1`).

## Formalization Notes

The notes below record three minor statement discrepancies in `main_arxiv.tex` (`arXiv:2602.02814v1`), together with the amended theorem statements and compiling counterexamples in the formalization.

### 1. Stage Index in the Full-State Bellman Lipschitz Recursion (Section 2.1, Remark 1)

- **Source location**: `main_arxiv.tex`, Section 2.1, Remark 1 (`lines 245–252`, formula at `line 249`).
- **Source statement**: For a full-state MDP with stage-`t` cost Lipschitz constant $L^c_t$ and transition Lipschitz constant $L^P_t$, Remark 1 states that the Lipschitz constant $\mathrm{Lip}(V^{\mathcal{M}}_t)$ of the optimal value function $V^{\mathcal{M}}_t$ satisfies
  $$\mathrm{Lip}(V^{\mathcal{M}}_t) \le L^c_t + L^P_{t+1} \mathrm{Lip}(V^{\mathcal{M}}_{t+1}).$$
- **Note**: By Bellman's equation $V^{\mathcal{M}}_t(s) = \min_{a \in \mathcal{A}} [c_t(s, a) + \int_{\mathcal{S}} V^{\mathcal{M}}_{t+1}(s')\, P_{S,t}(ds' \mid s, a)]$, the one-step transition from stage $t$ to stage $t+1$ is governed by $P_{S,t}$ (with Lipschitz constant $L^P_t$), not $P_{S,t+1}$. Hence the backward inequality for the Lipschitz constant is
  $$\mathrm{Lip}(V^{\mathcal{M}}_t) \le L^c_t + L^P_t \mathrm{Lip}(V^{\mathcal{M}}_{t+1}).$$
- **Formalization**:
  - Amended statement: `Papers.arxiv_2602_02814.remark_1_bellman_lipschitz` in [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean).
  - Compiling counterexample: `Papers.arxiv_2602_02814.remark_1_typo_counterexample` in [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean) constructs a 3-stage deterministic MDP ($T = 3$, $\mathcal{S} = \mathbb{R}$, $\mathcal{A} = \{*\}$) with strictly positive Lipschitz constants $L^c_0 = 1/4$, $L^c_1 = 1$, $L^c_2 = 1/4$ ($c_t(s, *) = L^c_t \max(0, \min(1, s))$), $P_{S,0}(\cdot \mid s, *) = \delta_{4s}$ ($L^P_0 = 4 > 0$), and $P_{S,1}(\cdot \mid s, *) = \delta_{s/2}$ ($L^P_1 = 1/2 > 0$), for which $\mathrm{Lip}(V^{\mathcal{M}}_1) \le 9/8$ and $\mathrm{Lip}(V^{\mathcal{M}}_0) \ge 4$, so $L^c_0 + L^P_1 \mathrm{Lip}(V^{\mathcal{M}}_1) \le 13/16 < 4 \le \mathrm{Lip}(V^{\mathcal{M}}_0)$.

### 2. Omitted $+1$ Coefficient in the Adaptive Learning $\delta_t$ Bound (Section 3.4)

- **Source location**: `main_arxiv.tex`, Section 3.4 (`lines 525, 550`).
- **Source statement**: Assuming the plant transition kernel $P_{X,\theta}$ satisfies $\mathcal{W}_1(P_{X,\theta}(\cdot \mid x, a), P_{X,\theta'}(\cdot \mid x', a)) \le L^P (d_{\mathcal{X}}(x, x') + d_{\Theta}(\theta, \theta'))$, Section 3.4 writes
  $$\delta_t \le L^P \eta_t + \eta_{t+1}.$$
- **Note**: On the joint state space $\mathcal{S} = \mathcal{X} \times \Theta$ equipped with the $\ell_1$ product metric $d_{\mathcal{S}}((x_1, \theta_1), (x_2, \theta_2)) = d_{\mathcal{X}}(x_1, x_2) + d_{\Theta}(\theta_1, \theta_2)$ and deterministic static parameter persistence $\theta_{t+1} = \theta_t$, the joint transition kernel $P_{S,t}(\cdot \mid (x, \theta), a) = P_{X,\theta}(\cdot \mid x, a) \otimes \delta_\theta$ satisfies $\mathcal{W}_1(P_{S,t}(\cdot \mid (x, \theta), a), P_{S,t}(\cdot \mid (x', \theta'), a)) \le \mathcal{W}_1(P_{X,\theta}(\cdot \mid x, a), P_{X,\theta'}(\cdot \mid x', a)) + d_\Theta(\theta, \theta') \le (L^P + 1)\, d_{\mathcal{S}}((x, \theta), (x', \theta'))$. Hence the joint kernel Lipschitz constant is $L^P + 1$ rather than $L^P$, yielding $\delta_t \le (L^P + 1)\eta_t + \eta_{t+1}$.
- **Formalization**:
  - Amended statements: `Papers.arxiv_2602_02814.adaptiveLearning_joint_lipP` and `Papers.arxiv_2602_02814.example_4_adaptive_learning` in [`Papers/arxiv_2602_02814/ExamplesBasic.lean`](Papers/arxiv_2602_02814/ExamplesBasic.lean).
  - Compiling counterexample: `Papers.arxiv_2602_02814.example_4_delta_typo_counterexample` in [`Papers/arxiv_2602_02814/ExamplesBasic.lean`](Papers/arxiv_2602_02814/ExamplesBasic.lean) constructs a 2-stage POMDP on $\mathcal{S} = \mathbb{R} \times \mathbb{R}$ with $P_{X,\theta}(\cdot \mid x, a) = \delta_0$ ($L^P = 0$) where $\mathcal{W}_1(P_{S,0}(\cdot \mid (0, 0), *), P_{S,0}(\cdot \mid (0, 1), *)) = 1 > 0 = L^P \, d_{\mathcal{S}}((0, 0), (0, 1))$.

### 3. Omitted $+\eta_{t+1}$ Term in the Mean-Field $\delta_t$ Bound (Section 3.6)

- **Source location**: `main_arxiv.tex`, Section 3.6 (`lines 722, 729`).
- **Source statement**: Combining Lemma 1 ($F^P_t(\eta) = L^{\bar{f}} \eta + 2 \bar{\gamma}$, $F^c_t(\eta) = L^{\bar{\ell}} \eta + 2\beta$) with $\eta_t \le \bar{r} := \sum_{i=1}^n \alpha_i r^i$, Section 3.6 writes
  $$\delta_t \le L^{\bar{f}} \bar{r} + 2 \bar{\gamma}$$
  and substitutes $(L^{\bar{f}} \bar{r} + 2 \bar{\gamma}) \sum_{\tau=t}^{T-1} \mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1})$ (while writing $L^{\bar{c}}$ in place of $L^{\bar{\ell}}$ in the first term) into the Section 3.6 display bound.
- **Note**: In Theorem 2, the transition-approximation error is defined by $\delta_t = F^P_t(\eta_t) + \eta_{t+1}$ rather than $F^P_t(\eta_t)$ alone. Substituting $\eta_t \le \bar{r}$ and $\eta_{t+1} \le \bar{r}$ yields
  $$\delta_t \le (L^{\bar{f}} + 1)\bar{r} + 2 \bar{\gamma},$$
  so the second term carries coefficient $((L^{\bar{f}} + 1)\bar{r} + 2 \bar{\gamma})$ in front of the exact stagewise sum $\sum_{\tau=t}^{T-2} \mathrm{Lip}(V^{\tilde{\mathcal{M}}}_{\tau+1})$ (for 0-indexed stages $0 \le t < T$, matching 1-indexed $\sum_{\tau=t}^{T-1}$ and $T - t$ stages remaining), and the first term uses $L^{\bar{\ell}}$ from Lemma 1.
- **Formalization**:
  - Amended statements: `Papers.arxiv_2602_02814.example_6_mean_field_bound` and `Papers.arxiv_2602_02814.example_6_mean_field_bound_real` in [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean), retaining the exact stagewise sum over `τ ∈ Finset.Ico t (P.horizon - 1)`.
  - Compiling counterexample: `Papers.arxiv_2602_02814.example_6_delta_typo_counterexample` in [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean) constructs a 1-particle ($n = 1$), 2-stage ($T = 2$) mean-field system with observation space $\mathcal{Y} = \mathbb{R}^1$ (`Fin 1 → ℝ`), observation noise bound $r = 1$ ($\bar{r} = 1$) holding almost surely under `P.initDist`, `P.kernel`, and every policy-induced `trajMeasure`, and Section 3.6's weighted-mean estimator $\mathcal{E}_t(h_t) = \sum_{i=1}^n \alpha_i y_t^i$ (`meanFieldPhi sys.weights (lastObs h_t)`), satisfying all standing assumptions with $L^{\bar{f}} = 0$, $\bar{\gamma} = 0$ on the probability-1 realized histories $h_0$ ($\eta_0(h_0) = 0 \le \bar{r}$) and $h_1$ ($\eta_1(h_1) = 1 \le \bar{r}$), while $\delta_0(h_0, h_1) = (L^{\bar{f}} \eta_0(h_0) + 2\bar{\gamma}) + \eta_1(h_1) = 1 > 0 = L^{\bar{f}} \bar{r} + 2\bar{\gamma}$.

## Source & Attribution

- **Title**: Sub-optimality bounds for certainty equivalent policies in partially observed systems
- **Authors**: Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang
- **Copyright**: Copyright © 2026 Berk Bozkurt, Aditya Mahajan, Ashutosh Nayyar, Yi Ouyang (retained by the original authors under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2602.02814> (`arXiv:2602.02814v1`, submitted 2026-02-02, `math.OC`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0, the original work and this adapted formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2602_02814/*.lean` and `README.md`) is an AI-generated mathematical formalization adapted from `arXiv:2602.02814v1`. No endorsement by or affiliation with the original authors is implied.

## Mathematical Overview & Scope

All mathematical definitions, assumptions, lemmas, theorems, corollaries, remarks, and worked examples in `main_arxiv.tex` (`arXiv:2602.02814v1`, Sections 2–4 and Appendix A) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms:

- **Canonical Measure-Theoretic Foundation**: Finite-horizon POMDPs and MDPs are modeled over standard Borel spaces (`StandardBorelSpace`) using Mathlib Markov kernels (`ProbabilityTheory.Kernel`, `IsMarkovKernel`) and regular conditional probability disintegration (`Measure.condKernel`, `Kernel.disintegrate`). Optimal transport distances are formalized via the 1-Wasserstein metric `TauCeti.wassersteinEDist 1` and kernel-mixture convexity (`PaperLib.MeasureTheory.OptimalTransport.KernelMixtureConvexity`).
- **Policy-Independent Beliefs & Approximate Information States (Sections 4.1–4.2)**: We construct the policy-independent belief kernel `beliefState P t : Kernel (History Y A t) S`, prove that it disintegrates the joint law of `(H_t, S_t)` under any measurable history-dependent policy (`beliefState_disintegrates_trajMeasure`), and prove the backward-induction Approximate Information State (AIS) sub-optimality theorem unconditionally in $\mathbb{R}_{\ge 0}^\infty$ (`theorem_3_ais` via `aisEBound`, together with the real-valued finite-Lipschitz specialization `theorem_3_ais_real`).
- **State Abstractions & Certainty Equivalent Sub-optimality Bounds (Sections 2.1–2.2, 4.3)**: We construct the abstract MDP `abstractMDP P φ` induced by a measurable state abstraction `φ : StateAbstraction S S'` with fiber-supported lifting kernels `(λ^P_t, λ^c_t)`, prove that the abstract state estimator `ℰ_t` together with `(c̃_t, P̃_t)` forms an `(ε_t, δ_t)`-AIS generator for `abstractMDP P φ` (Lemmas 2–4: `lemma_1_ap1`, `lemma_2_dWas`, `lemma_3_ap2`), deduce the abstract certainty equivalent sub-optimality bound (`theorem_2_main_abstract`, `theorem_2_main_abstract_real`), and specialize via the identity abstraction `StateAbstraction.id` to obtain the full-state certainty equivalent bound (`theorem_1_main`, `theorem_1_main_real`), exact-state corollary (`corollary_1_eta_zero`, comparing against `mdpInfOptimalValue` without requiring measurable selection on $\mathcal{M}$), and full-state Bellman Lipschitz recursion (`remark_1_bellman_lipschitz`).
- **Control & Learning Applications (Sections 3.1–3.6, Appendix A)**: We formalize all six application examples:
  1. Bounded observation noise (`example_1_bounded_obs_noise`),
  2. Intermittently degraded observations (`example_2_intermittent_obs`),
  3. State quantization (`example_3_state_quantization`, chaining the `(η_t, ε_t, δ_t)` bounds into `theorem_2_main_abstract`),
  4. Adaptive learning of unknown parameters (`example_4_adaptive_learning_estError`, `adaptiveLearning_joint_lipP`, `example_4_adaptive_learning`),
  5. Event-triggered networked control (`example_5_event_triggered_control`),
  6. Mean-field multi-agent control (Lemma 1: `lemma_4_mean_field`, `example_6_mean_field_bound`, `example_6_mean_field_bound_real`), along with a concrete continuous-state joint non-vacuity witness (`joint_nonvacuity_witness`).

## Module Map

- [`Papers/arxiv_2602_02814/Model.lean`](Papers/arxiv_2602_02814/Model.lean): Histories (`History`), policies (`HistoryPolicy`, `MarkovPolicy`), finite-horizon MDPs (`MDPModel`, `mdpPolicyValue`, `mdpInfOptimalValue`, `SatisfiesMeasurableSelection`, `mdpOptimalValue`, `mdpOptimalValue_eq_bellman`), POMDPs (`POMDPModel`, `stateKernel`, `obsKernel`), policy-independent belief states (`beliefState`, `predBelief`, `beliefState_disintegrates_trajMeasure`), and POMDP value functions (`pomdpPolicyValue`, `pomdpOptimalValue`).
- [`Papers/arxiv_2602_02814/AIS.lean`](Papers/arxiv_2602_02814/AIS.lean): Extended-real Lipschitz seminorm bridge (`lipConst`), AIS generators (`AISGenerator`, `IsAISGenerator`), AIS value recursion (`aisOptimalValue`, `aisPolicy`, `aisBound`, `aisEBound`), and Theorem 3 (`theorem_3_ais`, `theorem_3_ais_real`).
- [`Papers/arxiv_2602_02814/MainTheorems.lean`](Papers/arxiv_2602_02814/MainTheorems.lean): State abstractions (`StateAbstraction`, `abstractMDP`), smoothness and estimation error (`AbstractSmoothnessAssumption`, `abstractEstError`, `SmoothnessAssumption`, `estError`), AIS verification (Lemmas 2–4: `lemma_1_ap1`, `lemma_2_dWas`, `lemma_3_ap2`), Theorem 2 (`theorem_2_main_abstract`, `theorem_2_main_abstract_real`), Theorem 1 (`theorem_1_main`, `theorem_1_main_real`), Corollary 1 (`corollary_1_eta_zero`, `corollary_1_eta_zero_real`), and Remark 1 (`remark_1_bellman_lipschitz`, `remark_1_typo_counterexample`).
- [`Papers/arxiv_2602_02814/ExamplesBasic.lean`](Papers/arxiv_2602_02814/ExamplesBasic.lean): Linear modulus bound (`smoothnessAssumption_of_linear`, `mdpLipConst`, `aisBound_linear_le_mul_mdpLipConst`) and Sections 3.1–3.4 (`example_1_bounded_obs_noise`, `example_2_intermittent_obs`, `example_3_state_quantization`, `example_4_adaptive_learning_estError`, `adaptiveLearning_joint_lipP`, `example_4_adaptive_learning`, `example_4_delta_typo_counterexample`).
- [`Papers/arxiv_2602_02814/ExamplesControl.lean`](Papers/arxiv_2602_02814/ExamplesControl.lean): Sections 3.5–3.6 (`example_5_event_triggered_control`, Lemma 1 `lemma_4_mean_field`, `example_6_mean_field_bound`, `example_6_mean_field_bound_real`, `example_6_delta_typo_counterexample`) and kernel witness tests (`joint_nonvacuity_witness`, `corollary_1_eta_zero_witness`, `lemma_4_mean_field_witness`).
