# Graph-Based ECG Synthesis with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, Bellman activation-consistency certificates, heart-torso volume-conductor forward pipeline, solver backends, and diagnostics-aware curation metrics from Yongjun Yoo, *Graph-Based ECG Synthesis with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation* (`arXiv:2606.26580v2`, `arXiv:2606.26580v2`).

## Formalization Notes

The notes below record a mathematical statement discrepancy identified while formalizing Yongjun Yoo, *Graph-Based ECG Synthesis with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation* (`arXiv:2606.26580v2`, `arXiv:2606.26580v2`), together with a compiling counterexample and sharp amended statements.

### 1. Two-Sided Bellman Comparison Bound (`thm:comparison`, `eq:comparison`, and `prop:supp_affine_comparison`)

#### Compiled source statement

In `arXiv:2606.26580v2`, `sections/02_methods.tex` (Theorem 2, Eq. `\label{eq:comparison}`) and `sections/s1_proofs.tex` (lines 230–237) state:

> Let $x \in X$ satisfy $\delta_{\mathrm{Bell}}(x) \le \delta$, and assume the greedy predecessor graph of $x$ is acyclic. Then $\|x - T\|_\infty \le m_{\max} \cdot \delta$, where $m_{\max}$ is the maximum greedy depth of $x$.

Likewise, `sections/s1_proofs.tex` (Proposition S6, lines 323–355) states that for $\tau : V \to \mathbb{R}$ with $\tau(s) = \beta$ on $S$, $\tilde\tau := \tau - \beta \in X$, $\alpha > 0$, and $\delta_{\mathrm{affBell}}(\tau; \alpha, \beta) \le \delta$, if the greedy predecessor graph of $\tilde\tau$ with respect to $F_{\alpha w}$ is acyclic, then $\|\tau - (\alpha T + \beta)\|_\infty \le m_{\max}\,\delta$ where $m_{\max}$ is the maximum greedy depth of $\tilde\tau$ under $F_{\alpha w}$.

#### Note

Telescoping along the greedy predecessor chain of $x$ from a source node $s \in S$ to $i \in V$ of hop length $m_x(i)$ gives
$$x(i) - \mathrm{cost}_w(\gamma_x(i)) \ge -m_x(i)\,\delta,$$
and since $T(i) \le \mathrm{cost}_w(\gamma_x(i))$, this establishes the **one-sided lower bound**
$$T(i) - x(i) \le m_x(i)\,\delta \le m_{\max}(x)\,\delta.$$
However, the **upper bound** $x(i) - T(i) \le m_T(i)\,\delta$ follows from Lemma S3 applied to a $T$-minimizing shortest path $\gamma_T(i)$, whose hop length $m_T(i)$ can strictly exceed $m_x(i)$ when $x$ routes through a short-hop slow detour while $T$ traverses a multi-hop fast conduction pathway.

#### Compiling counterexample (`ComparisonCounterexample.lean`)

In `Papers/arxiv_2606_26580/ComparisonCounterexample.lean` (`exists_euclidean_comparison_counterexample` and `exists_euclidean_affine_comparison_counterexample`), we construct a connected 7-vertex planar graph embedded in `EuclideanSpace ℝ (Fin 2)` with source set $S = \{0\}$, positive node conduction speeds $v(i) > 0$, and exact Euclidean travel-time edge weights $w_{ij} = \|p_i - p_j\|_2 / \max\{v(i), v(j)\}$:

- Fast spine $0 - 1 - 2 - 3 - 4 - 5$ along $p_k = (7k, 0)$ with edge travel time $1/100$, so $T(4) \le 4/100$.
- Slow two-hop branch $0 - 6 - 5$ via $p_6 = (0, 12)$ with $w_{06} = 5/2$ and $w_{65} = 3/5$.
- Positive candidate field $x \in X$ with $x(0) = 0$, $x(1) = 1$, $x(2) = 2$, $x(3) = 3$, $x(4) = 311/100$, $x(5) = 211/100$, and $x(6) = 5/2$.

Every non-source vertex has a unique greedy predecessor forming an acyclic predecessor tree of maximum greedy depth $m_{\max}(x) = 3$, and the Bellman residual satisfies $\delta_{\mathrm{Bell}}(x) = 99/100 \le \delta = 1$. Yet at vertex $4$,
$$\|x - T\|_\infty \ge |x(4) - T(4)| \ge \frac{311}{100} - \frac{4}{100} = \frac{307}{100} = 3.07 > 3 = m_{\max}(x) \cdot \delta.$$
Scaling by $\alpha > 0$ and shifting by $\beta \in \mathbb{R}$ similarly refutes the unamended two-sided $m_{\max}(\tilde\tau; \alpha w)\,\delta$ bound in Proposition S6.

#### Formalized repairs (`ComparisonCertificate.lean`)

1. **Unconditional one-sided lower bound** (`eikonalTimeReal_sub_le_greedyDepth_mul`, `eikonalTimeReal_sub_le_maxGreedyDepth_mul`): $T(i) - x(i) \le m_x(i)\,\delta \le m_{\max}(x)\,\delta$.
2. **Unconditional one-sided upper bound** (`sub_eikonalTimeReal_le_eikonalHopDepth_mul`): $x(i) - T(i) \le m_T(i)\,\delta$, where $m_T(i)$ is the minimum hop length of a $T$-achieving walk from $S$ to $i$.
3. **Sharp two-sided comparison certificate** (`norm_sub_eikonalTimeReal_le_max_depth_mul`, `extSupDist_eikonalTime_le_max_depth_mul`, and affine counterpart `norm_sub_affine_eikonalTimeReal_le_max_depth_mul`):
   $$\|x - T\|_\infty \le \max\bigl(m_{\max}(x),\, m_{\max}(T)\bigr) \cdot \delta, \qquad \|\tau - (\alpha T + \beta)\|_\infty \le \max\bigl(m_{\max}(\tilde\tau; \alpha w),\, m_{\max}(T)\bigr) \cdot \delta.$$
4. **Exact $m_{\max}(x)\,\delta$ bound under hop-depth dominance or shared greedy predecessors** (`norm_sub_eikonalTimeReal_le_maxGreedyDepth_mul`, `norm_sub_eikonalTimeReal_le_maxGreedyDepth_mul_of_shared_pred`): recovers $\|x - T\|_\infty \le m_{\max}(x)\,\delta$ whenever $m_{\max}(T) \le m_{\max}(x)$, in particular whenever $x$ and $T$ admit a common greedy predecessor map.
5. **Unconditional worst-case bound** (`norm_sub_eikonalTimeReal_le_card_sub_one_mul`, `norm_sub_affine_eikonalTimeReal_le_card_sub_one_mul`): $\|x - T\|_\infty \le (|V| - 1)\,\delta$, matching Remark S4 without extra hypotheses.

## Source & Attribution

- **Title**: *Graph-Based ECG Synthesis with Activation-Consistency Certification and Diagnostics-Aware Morphology Curation*
- **Author(s)**: Yongjun Yoo
- **Copyright**: Copyright © 2026 Yongjun Yoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26580 (`arXiv:2606.26580v2`, `arXiv:2606.26580v2`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra axioms.

- **Formalized mathematical content**: Every mathematical definition, equation, lemma, proposition, theorem, and remark in the compiled manuscript (`sections/02_methods.tex`, `sections/03_results.tex` §3.4, `sections/s1_proofs.tex`, and `sections/s2_metrics.tex`) is formalized, including a sharp refinement and compiling 2D Euclidean counterexample for the two-sided Bellman comparison bound (`Theorem 2` / `Proposition S6`, documented in `## Formalization Notes`).
- **Simulation & empirical sections**: Sections `3.1`–`3.3` and `3.5`–`3.6` report numerical simulation experiments on a 1,321-node cardiac graph and downstream U-Net segmentation benchmarks on PTB-XL+; their underlying mathematical operators, interval proxies, recovery scores, curation policies, and feature-space coverage bounds are formalized, while numerical simulation logs and empirical training runs are outside the scope of deductive proof.

## Module Inventory

| Module | Mathematical Content & Paper Correspondence |
|:--- |:--- |
| `Papers/arxiv_2606_26580.lean` | Root umbrella exporting all formalized modules in `Papers.arxiv_2606_26580`. |
| `Papers/arxiv_2606_26580/BellmanOperator.lean` | Symmetric travel-time weights (`eq:weight`), multi-source shortest-path Eikonal activation time (`eq:eikonal_time`), Bellman operator (`eq:bellman_op`), extended and real $\ell^\infty$ Bellman residuals (`eq:bellman_residual`), monotonicity (`lem:supp_mono`), $\ell^\infty$-nonexpansiveness (`lem:supp_nonexp`), approximate dynamic programming path estimate (`lem:supp_path_estimate`), existence and uniqueness of the Bellman fixed point (`thm:bellman_fp`), positive-weight homogeneity (`lem:supp_scaled_homogeneity`), and affine-calibrated residuals (`eq:affine_residual`). |
| `Papers/arxiv_2606_26580/ForwardSynthesis.lean` | Unified anatomical heart graph (`sec:heart_graph`), Fredholm solvability and gauge uniqueness of the quasi-static extracellular balance `L_cond φ_e = - L_prop V_m` (`eq:phi_e`), torso Dirichlet block solver and discrete maximum/minimum principle (`eq:torso_forward`), standard 12-lead ECG projection and end-to-end gauge invariance, Eikonal-template (`ET`, `eq:et`) and myocardial pseudo-diffusion reaction-eikonal (`RE`, `eq:re`) backends, and a concrete 13-compartment heart-torso instantiation. |
| `Papers/arxiv_2606_26580/DiagnosticsCuration.lean` | Activation and recovery control vectors (`eq:theta_act`, `eq:theta_rep`), normalized knob-feature sensitivity and block disentanglement index (`sec:results_sensitivity`), order-statistic empirical quantiles, mechanism-aware QRS/PR/QT interval proxies (`Eqs. (S1)–(S6)`), recovery plausibility score (`Eq. (S7)`), two-stage policy-based acceptance (`sec:curation`), and feature-space coverage bounds (`Eq. (S8)`). |
| `Papers/arxiv_2606_26580/ComparisonCertificate.lean` | Greedy predecessor sets $\Pi_x(i)$, acyclic greedy predecessor graphs, greedy hop depth $m_x(i)$ vs. shortest-path Eikonal hop depth $m_T(i)$, sharp one-sided and two-sided Bellman comparison bounds (`thm:comparison`, `eq:comparison`), worst-case $(N - 1)\,\delta$ bound (`Remark S4`), affine-calibrated comparison bounds (`prop:supp_affine_comparison`), and end-to-end error propagation to QRS/PR proxies and 12-lead ECGs. |
| `Papers/arxiv_2606_26580/ComparisonCounterexample.lean` | Concrete 7-vertex connected 2D Euclidean travel-time counterexample (`exists_euclidean_comparison_counterexample` and `exists_euclidean_affine_comparison_counterexample`) illustrating the role of shortest-path hop depth $m_{\max}(T)$ in the two-sided comparison bound, plus joint multi-chamber cardiac-torso pipeline non-vacuity (`canonicalHeart_joint_pipeline_nonvacuous`). |
