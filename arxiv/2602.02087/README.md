# Efficient Swap Regret Minimization in Combinatorial Bandits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, and
Ioannis Panageas, *Efficient Swap Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`).

## Formalization Notes

All formalizations, counterexamples, and amended statements below are verified in Lean 4 under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). References target the
compiled LaTeX source of Kontogiannis, Pollatos, Mertikopoulos, and Panageas, *Efficient Swap
Regret Minimization in Combinatorial Bandits* (`arXiv:2602.02087v1`).

### 1. Unrestricted $1 / (4 d^3)$ Minimum-Eigenvalue Bound for Barycentric Spanners

- **Compiled location**: `5-combcp.tex:61–65` (Lemma 3.5) and
  `appendix.tex:311–352` (Lemma F.3).
- **Note**: The compiled lemma asserts unconditionally for any combinatorial
  bandit action set $\mathcal{A} \subseteq \{0, 1\}^d$ (with $\|M\|_1 = m$) and the uniform
  distribution $\mu$ on a $2$-approximate (respectively $C$-approximate) barycentric spanner $S$
  of $\mathcal{A}$ that $\lambda_{\min}(\Sigma(\mu)) \ge 1 / (4 d^3)$ (respectively
  $1 / (C^2 d^3)$). Its proof (`appendix.tex:350`) cites Bubeck, Cesa-Bianchi, and Kakade
  (COLT 2012, proof of Theorem 4) and Cesa-Bianchi and Lugosi (*Combinatorial bandits*, JCSS 2012)
  to claim that every combinatorial action set admits a reference distribution $\mu'$ with
  $\lambda_{\min}(\Sigma(\mu')) \ge 1 / d$. Without further hypotheses (or a different normalization
  such as unit-normalized vectors $M / \|M\|_2$), unnormalized co-occurrence matrices
  $\Sigma(\mu') = \mathbb{E}[M M^\top]$ on full-rank $\{0, 1\}^d$ sets with $\|M\|_1 = m$ need not
  admit such a distribution $\mu'$, and the uniform distribution over an exact ($1$-approximate)
  barycentric spanner can fall strictly below $1 / (4 d^3)$.
- **Compiling counterexample**:
  `Papers.arxiv_2602_02087.exists_uniformCombActionSet_spanner_minEigenvalue_lt`
  (`Papers/arxiv_2602_02087/SpectralVariance.lean`) constructs an explicit full-rank uniform
  combinatorial action set $A \subseteq \{0, 1\}^{20}$ ($d = 20$, $m = 9$) and an exact
  ($1$-approximate, hence $2$-approximate) barycentric spanner $b$ of $A$ satisfying
  $$\lambda_{\min}(\Sigma(\mu)) \le \frac{1}{37420} < \frac{1}{32000} = \frac{1}{4 \cdot 20^3} < \frac{1}{20^3}.$$
- **Formalized statement**: The relative spanner transfer inequality `spanner_minEigenvalue_ge_div`
  ($\lambda_{\min}(\Sigma(\mu)) \ge \lambda_{\min}(\Sigma(\mu')) / (C^2 d^2)$, `appendix.tex:348`)
  holds unconditionally. Adding the explicit John-type existence hypothesis
  $\exists \mu' \in \Delta(\mathcal{A}),\, 1 / d \le \lambda_{\min}(\Sigma(\mu'))$ yields
  $\lambda_{\min}(\Sigma(\mu)) \ge 1 / (C^2 d^3)$ (`spanner_minEigenvalue_ge_inv_cube_of_exists`)
  and $\ge 1 / (4 d^3)$ (`spanner_minEigenvalue_ge_inv_four_cube_of_exists`). All general
  spanner-based downstream bounds (`thm_combcp_no_regret`, `swapComBCP_noSwapRegret`,
  `swapComBand_spanner_noSwapRegret`, `swapComBand_spanner_anytime_noSwapRegret`) carry this
  hypothesis explicitly, and it is discharged unconditionally for $m$-sets in
  `minEigenvalue_mSetUniformPMF_ge` (`ComBCPExternal.lean`), `swapComBCP_mSet_noSwapRegret`, and
  `swapComBCP_mSet_anytime` (`ComBCP.lean`).

### 2. Unprojected Initialization $q_1 = [1/d, \dots, 1/d] \notin \mathcal{P}$ in Algorithm 2

- **Compiled location**: `5-combcp.tex:9, 17` (Algorithm 2), `5-combcp.tex:98–100` (Theorem 3.9),
  and `main_result.tex:8–12` (Theorem 4.1).
- **Note**: Algorithm 2 initializes $q_{k,l,1} = [1/d, \dots, 1/d]$ without projecting onto
  $\mathcal{P}$ and immediately applies Carathéodory decomposition
  $m q_{k,l,1} = \sum_{M \in \mathcal{A}} \widetilde{p}_{k,l,1}(M) M$, which requires
  $[1/d, \dots, 1/d] \in \mathcal{P}$. Even for full-rank uniform combinatorial action sets
  admitting an exact barycentric spanner and satisfying John's eigenvalue condition
  $\exists \mu',\, 1/d \le \lambda_{\min}(\Sigma(\mu'))$, $[1/d, \dots, 1/d]$ can lie outside
  $\mathcal{P}$.
- **Compiling counterexample**:
  `Papers.arxiv_2602_02087.exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`
  (`Papers/arxiv_2602_02087/ComBCPCounterexample.lean`) constructs an explicit $d = 10, m = 4$
  uniform combinatorial action set satisfying full span, $1$-approximate barycentric spanner
  existence, and $\exists \mu',\, 1/10 \le \lambda_{\min}(\Sigma(\mu'))$, while
  $[1/10, \dots, 1/10] \notin \mathcal{P}$.
- **Formalized statements**: `thm_combcp_no_regret` (`ComBCPExternal.lean`) and
  `swapComBCP_noSwapRegret` (`ComBCP.lean`) surface `hq₀_mem` explicitly;
  `thm_combcp_no_regret_general` supports arbitrary strictly positive
  $q_0 \in \mathcal{P}$ with entry lower bound $c_0$, and `inv_dim_mem_scaledActionPolytope_mSetActions`
  / `swapComBCP_mSet_noSwapRegret` discharge `hq₀_mem` unconditionally for $m$-sets.

### 3. Mixing Penalty Power in Proposition 3.11

- **Compiled location**: `5-combcp.tex:119–124` (Proposition 3.11).
- **Note**: In the main body, Proposition 3.11 bounds the external regret of
  `Lazy-ComBCP` on a $H^k$-round interval by
  $$\mathrm{Reg}_H \le m \mathbb{E}\!\left[\sum_{h=1}^H q_{k,l}^* \cdot \widetilde{X}_h - \sum_{h=1}^H q_h \cdot \widetilde{X}_h\right] + \gamma H^{k-1}.$$
  Because there are $H$ meta-days in the interval, each contributing up to $H^{k-1}$ reward
  (in 1-indexed scale notation $k \in \{1, \dots, K - 1\}$), summing the $\gamma$-mixing term over
  $h = 1, \dots, H$ produces $+\gamma H^k$ (the bound actually used in `appendix.tex:576`), rather
  than $+\gamma H^{k-1}$.
- **Compiling counterexample**:
  `Papers.arxiv_2602_02087.prop_combcp_counterexample`
  (`Papers/arxiv_2602_02087/ComBCPCounterexample.lean`) constructs an explicit instance on
  $2$-sets $\binom{[4]}{2}$ (`mSetActions 4 2`, $d = 4$, $m = 2$) with $H = 400^3$, $K = 2$,
  $T = H$, scale $k = 0$ (1-indexed $k_{\mathrm{paper}} = 1$), $l = 0$, $R_t = [0, 0, 0, 1]$,
  $\gamma = H^{-1/3} = 1/400$, and $\eta_0 = (64 \sqrt{2} H^{2/3})^{-1}$, and proves that for
  **every** valid Carathéodory decomposition `decomp`, **every** KL Bregman projection `proj`, and
  **every** optimal hindsight action $M^* \in A$, the $+\gamma H^{k-1}$ bound is strictly smaller
  than `lazyIntervalExternalRegret`.
- **Formalized statement**: `Papers.arxiv_2602_02087.prop_combcp_repaired`
  (`Papers/arxiv_2602_02087/ComBCPBounds.lean`) establishes the exact identity
  `lazyIntervalExternalRegret_combcp_eq` and the sharp inequality with mixing penalty $+\gamma H^k$
  (`γ * (H : ℝ) ^ k.1 * (H : ℝ)` in 0-indexed `k : Fin K`, matching `appendix.tex:576`).

### 4. Intermediate Quadratic-Form Step in the Variance Analyses

- **Compiled location**: `appendix.tex:468` (proof of Lemma F.4 / Lemma 3.14) and
  `appendix.tex:827` (proof of Lemma G.2).
- **Note**: Both variance proofs pass from
  $\mathbb{E}_{k,l,h}[\widehat{M}_{k,l,h}^2 \cdot \widetilde{R}_{k,l,h,\tau}^2]$ to
  $\mathbb{E}_{k,l,h}[M_{k,l,h,\tau}^\top \Sigma_{k,l,h,\tau}^{-1} \widehat{M}_{k,l,h}
  \widehat{M}_{k,l,h}^\top \Sigma_{k,l,h,\tau}^{-1} M_{k,l,h,\tau}]$ (with $\Sigma^+$ in
  `appendix.tex:827`), conflating $\sum_i \widehat{M}_i (\widetilde{R}_i)^2$ with
  $(\widehat{M} \cdot \widetilde{R})^2$. Because the coordinates of
  $\widetilde{R} = r \Sigma^+ M_\tau$ need not share the same sign, cross terms can cancel in
  $(\widehat{M} \cdot \widetilde{R})^2$ while contributing positively to $\widehat{M} \cdot
  \widetilde{R}^2$.
- **Compiling counterexample**:
  `Papers.arxiv_2602_02087.variance_step_appendix_counterexample`
  (`Papers/arxiv_2602_02087/ComBCPCounterexample.lean`) uses $2$-sets $\binom{[3]}{2}$
  (`mSetActions 3 2`, $d = 3$, $m = 2$) with uniform exploration $\mu = \mathrm{mSetUniformPMF}$
  and constant valid reward $R_0 = [1/2, 1/2, 1/2]$ (so $\Sigma(\mu)$ is positive definite and
  $\Sigma(\mu)^{-1} M = \Sigma(\mu)^+ M = \frac{3}{2}(2 M - \mathbf{1})$), proving:
  1. Pointwise for all distinct $\widehat{M} \neq M_\tau$ in $A$, the LHS equals $9/2$ while the
     RHS (with either $\Sigma^{-1}$ or $\Sigma^+$) equals $0$.
  2. In expectation under the actual meta-day $h = 0$ policies $(\widetilde{p}_0, \widehat{p}_0)
     = (\mu, \mu)$ of **every** `Lazy-ComBCP` instance (for any valid `decomp`, `proj`) and every
     `Lazy-ComBand` instance on `mSetActions 3 2`, the LHS expectation equals $9/2$, strictly
     exceeding the RHS expectation $3$.
- **Amended proof**: In `ComBCPBounds.lean` (`lem_combcp_bounded_variance`) and `ComBandCore.lean`
  (`lazyComBand_aggEstReward_sq_dotProduct_le_sharp`), bounding $\widehat{M}_i \le 1$ coordinatewise
  yields $\widehat{M} \cdot \widetilde{R}_\tau^2 \le \|\widetilde{R}_\tau\|_2^2 \le M_\tau^\top
  \Sigma_\tau^{+2} M_\tau$ directly, bypassing the intermediate step and avoiding any factor of
  $m$ before applying Lemma 3.13 (Appendix E, Lemma E.1). All downstream variance and regret bounds
  remain true (and in `Lazy-ComBand`, `lazyComBand_aggEstReward_sq_dotProduct_le_sharp` saves a
  factor of $m^2$ over Lemma G.2(3), yielding the $m d$ factor used in Lemma G.2 / Theorem G.4).

### 5. Action-Set Cardinality Edge Case ($m = 1$) in `Lazy-ComBand` and `Swap-ComBand`

- **Compiled location**: Appendix G, Theorem G.4 and Theorem G.5 (`appendix.tex:916`).
- **Note**: The `Lazy-ComBand` and `Swap-ComBand` regret bounds use $|\mathcal{A}| \le d^m$ to
  bound $\log |\mathcal{A}| \le m \log d$. For a general combinatorial action set
  $\mathcal{A} \subseteq \{0, 1\}^d$ with $\|M\|_1 \le m$, if $m = 1$ and $\mathcal{A}$ contains
  both the zero vector $0$ and all $d$ standard basis vectors, then $|\mathcal{A}| = d + 1 > d^1$
  (witnessed at $d = 2, m = 1$ by `exists_isCombActionSet_one_card_gt_pow` in
  `ComBCPCounterexample.lean`; in general, `card_le_pow_add_one_of_isCombActionSet` establishes
  $|\mathcal{A}| \le d^m + 1$). Requiring either that every action is nonzero
  (`hnonzero : ∀ M ∈ A, M ≠ 0`, which holds automatically for uniform action sets with
  $\|M\|_1 = m \ge 1$) or that $2 \le m$ ensures $|\mathcal{A}| \le d^m$
  (`card_le_pow_of_isCombActionSet_nonzero` and `card_le_pow_of_isCombActionSet_two_le` in
  `Papers/arxiv_2602_02087/ComBandCore.lean`).
- **Formalized statements**: In `Papers/arxiv_2602_02087/ComBand.lean`, Theorem G.4 and
  Theorem G.5 are proved under an explicit cardinality hypothesis
  (`lazyComBand_externalRegret_le_of_card_le`, `swapComBand_combSwapRegret_le_explicit_of_card_le`),
  under `hnonzero` (`lazyComBand_externalRegret_le`, `swapComBand_noSwapRegret`), and under
  `2 ≤ m` (`lazyComBand_externalRegret_le_of_two_le`, `swapComBand_noSwapRegret_of_two_le`).

## Source & Attribution

- **Title**: *Efficient Swap Regret Minimization in Combinatorial Bandits*
- **Author(s)**: Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, Ioannis Panageas
- **Copyright**: Copyright © 2026 Andreas Kontogiannis, Vasilis Pollatos, Panayotis Mertikopoulos, Ioannis Panageas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.02087 (`arXiv:2602.02087v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Extensive-form swap-regret lower bound (Corollary 4.3)**: The combinatorial bandit
  swap-regret lower bounds `combSwapRegret_lower_bound_prior` and `combSwapRegret_lower_bound` in
  `Papers/arxiv_2602_02087/MultiScaleRegret.lean` are conditional on the explicit `: Prop`
  hypothesis `ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis` (defined in
  `PaperLib/Probability/Decision/OnlineRegret/SwapRegret.lean`), representing Theorem 4.1 of the
  cited unrefereed preprint by Daskalakis, Farina, Golowich, Sandholm, and Zhang
  (`arXiv:2406.13116`).

## Mathematical Scope

All results in `Papers/arxiv_2602_02087/` and the supporting `PaperLib` modules are proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s
and zero custom axioms.

Three classes of dependencies and scope boundaries should be noted upfront:

1. **Tightness lower bound (Corollary 4.3)**: As recorded under `## Conditional Hypotheses`,
   `combSwapRegret_lower_bound_prior` and `combSwapRegret_lower_bound` are conditional on
   `ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis` (`arXiv:2406.13116`).
2. **Spanner eigenvalue hypothesis and source repairs**: As detailed in
   `## Formalization Notes`, the unrestricted $1 / (4 d^3)$ minimum-eigenvalue bound in
   `5-combcp.tex:61–65` / `appendix.tex:311–352` does not hold without an additional reference
   exploration hypothesis (`exists_uniformCombActionSet_spanner_minEigenvalue_lt`), and Algorithm 2's
   unprojected initialization $q_1 = [1/d,\dots,1/d]$ requires $q_1 \in \mathcal{P}$
   (`exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`). General
   `Swap-ComBCP` and spanner-based `Swap-ComBand` theorems (`thm_combcp_no_regret`,
   `swapComBCP_noSwapRegret`, `swapComBand_spanner_noSwapRegret`,
   `swapComBand_spanner_anytime_noSwapRegret`) therefore include the John-type condition
   $\exists \mu',\, 1/d \le \lambda_{\min}(\Sigma(\mu'))$ (together with $q_0 = [1/d,\dots,1/d]
   \in \mathcal{P}$ for `Lazy-ComBCP`), and both hypotheses are discharged unconditionally for
   $m$-sets $\binom{[d]}{m}$ (`swapComBCP_mSet_noSwapRegret`, `swapComBCP_mSet_anytime`). Two
   further compiled discrepancies (`5-combcp.tex:122` and `appendix.tex:468, 827`) are refuted by
   compiling counterexamples and repaired in `ComBCPBounds.lean` and `ComBandCore.lean`, and the
   $m = 1$ edge case for $|\mathcal{A}| \le d^m$ in `Lazy-ComBand` / `Swap-ComBand` is handled via
   `hnonzero` or `2 ≤ m`.
3. **Oracles and runtime complexity**: Per-iteration computational complexity remarks citing
   external polynomial-time algorithms (e.g., Carathéodory decomposition, generalized-KL Bregman
   projection, interior-point methods on path polytopes, and weight pushing in DAGs) are modeled via
   explicit mathematical oracle specifications (`Optimization.LinearMaxOracle`,
   `Optimization.awerbuchKleinbergOracleCalls_le`, `IsPolytopeDecomp`, `IsPolytopeKLProj`, and
   exact linear maximization oracles in `CombinatorialSettings.lean` and `DagEqualization.lean`)
   rather than a formal Turing-machine or RAM runtime model.

## Module Map

### Supporting Reusable Modules (`PaperLib/`)

- `PaperLib/Optimization/Combinatorial/BarycentricSpanner.lean` (`Optimization`):
  $C$-approximate barycentric spanners, existence of exact (`1`-approximate) spanners on compact
  spanning subsets, spanner co-occurrence Loewner domination, and the Awerbuch–Kleinberg
  two-stage oracle algorithm (`awerbuchKleinbergSpanner`) with its $2 d (\lfloor d \log d / \log C \rfloor + 2)$
  oracle-call bound (`awerbuchKleinbergOracleCalls_le`).
- `PaperLib/Probability/Decision/OnlineRegret/SwapRegret.lean` (`ProbabilityTheory`):
  finite-expert swap regret, dominance over external regret, equivalence to external regret for
  time-invariant policies, epoch subadditivity, causal full-information trajectory distributions on
  polytopes, and `ProbabilityTheory.DaskalakisExtensiveFormSwapLowerBoundHypothesis`.

### Paper Modules (`Papers/arxiv_2602_02087/`, `namespace Papers.arxiv_2602_02087`)

- [`Defs.lean`](Papers/arxiv_2602_02087/Defs.lean): combinatorial binary action sets ($\|M\|_1 \le m$ and $\|M\|_1 = m$),
  convex hull $\mathcal{M}$ and scaled polytope $\mathcal{P}$, `[0, 1]`-bounded oblivious reward
  sequences, causal bandit learners, sequential trajectory `PMF`s, external/swap regret, convex
  mixtures, co-occurrence matrices $\Sigma(p)$, and Moore–Penrose reward estimators
  $\widetilde{R} = r \Sigma(p)^+ M$.
- [`MultiScaleProtocol.lean`](Papers/arxiv_2602_02087/MultiScaleProtocol.lean): 0-indexed meta-day and restart-interval
  partitioning, abstract lazy scale-learner policies, and the causal Master Multi-Scale Algorithm
  with prefix measurability of completed meta-day reward aggregates.
- [`MultiScaleRegret.lean`](Papers/arxiv_2602_02087/MultiScaleRegret.lean): time-invariant laziness bound (Proposition 3.1),
  multi-scale swap-to-external regret decomposition (Lemma 3.2), causal Doubling Trick anytime
  guarantees (Lemma 4.2 / Appendix D, Lemma D.1), and tightness lower bounds (Corollary 4.3).
- [`SpectralVariance.lean`](Papers/arxiv_2602_02087/SpectralVariance.lean): orthogonal projection identity
  $\Sigma \Sigma^+ x = x^\parallel$ (Lemma G.1), Weyl minimum-eigenvalue bounds under exploration
  mixing, trajectory second-moment bound $\mathbb{E}[M_t^\top \Sigma_t^{+2} M_t] \le d / (\gamma
  \lambda_{\min})$ (Lemma 3.13 / Lemma E.1), repaired spanner eigenvalue transfer (Lemma 3.5 /
  Lemma F.3), and the $d = 20, m = 9$ counterexample
  (`exists_uniformCombActionSet_spanner_minEigenvalue_lt`).
- [`CombinatorialSettings.lean`](Papers/arxiv_2602_02087/CombinatorialSettings.lean): Carathéodory decomposition and
  generalized-KL projection predicates, the $(4n + 1)$-edge DAG `CombEXP` counterexample
  (Appendix F.3), and concrete action sets with linear maximization oracles and spectral/cardinal
  properties for $m$-sets, spanning trees (Kruskal), $k$-forests (greedy truncated graphic
  matroid), permutations, and truncated permutations (Hungarian algorithm).
- [`DagEqualization.lean`](Papers/arxiv_2602_02087/DagEqualization.lean): György–Linder–Lugosi–Ottucsák DAG path-length
  equalization adding at most $(K - 2)(V - 2) + 1$ zero-weight vertices/edges, weight-preserving
  path bijection, and backward dynamic-programming linear maximization oracle
  (`equalizedPathLinearMaxOracle`).
- [`ComBCPCore.lean`](Papers/arxiv_2602_02087/ComBCPCore.lean): generalized-KL Pythagorean inequality, Online Mirror
  Descent on $\mathcal{P}$ (Lemma 3.12 / Lemma F.6), and Algorithm 2 (`Lazy-ComBCP` /
  `Swap-ComBCP`).
- [`ComBCPBounds.lean`](Papers/arxiv_2602_02087/ComBCPBounds.lean): optimal deterministic policy decomposition (Proposition
  3.10 / Proposition F.5), estimator unbiasedness, boundedness, and repaired bounded variance
  (Lemmas 3.8 & 3.14 / Lemma F.4), and amended Proposition 3.11 (`prop_combcp_repaired`).
- [`ComBCPExternal.lean`](Papers/arxiv_2602_02087/ComBCPExternal.lean): primal surrogate regret and no-external-regret
  bounds for `Lazy-ComBCP` (Theorem 3.9 / Theorem F.7), together with the $m$-set uniform spectral
  lower bound $\lambda_{\min}(\Sigma(\mu_{\mathrm{unif}})) \ge 1/d$ and polytope membership
  $[1/d,\dots,1/d] \in \mathcal{P}$.
- [`ComBCPCounterexample.lean`](Papers/arxiv_2602_02087/ComBCPCounterexample.lean): explicit $\binom{[4]}{2}$
  counterexample to unmodified Proposition 3.11 (`prop_combcp_counterexample`), $\binom{[3]}{2}$
  counterexample to the intermediate variance step at `appendix.tex:468` and `827`
  (`variance_step_appendix_counterexample`), $d = 10, m = 4$ counterexample to unprojected
  Algorithm 2 initialization (`exists_uniformCombActionSet_john_inv_dim_not_mem_polytope`), and
  $d = 2, m = 1$ cardinality counterexample (`exists_isCombActionSet_one_card_gt_pow`).
- [`ComBCP.lean`](Papers/arxiv_2602_02087/ComBCP.lean): `Swap-ComBCP` no-swap-regret theorem (Theorem 4.1 / Theorem F.8),
  explicit $2$-approximate barycentric spanner construction for $m$-sets (`mSetTwoApproxSpanner`),
  and unconditional fixed-horizon and anytime $m$-set swap-regret guarantees.
- [`ComBandCore.lean`](Papers/arxiv_2602_02087/ComBandCore.lean): combinatorial action-space cardinality bounds
  $|\mathcal{A}| \le d^m$, `Lazy-ComBand` / `Swap-ComBand` definitions (Algorithm 4), and
  unbiasedness, boundedness, and strengthened variance bounds (Lemma G.2).
- [`ComBand.lean`](Papers/arxiv_2602_02087/ComBand.lean): exponential-weights Online Mirror Descent on
  $\Delta(\mathcal{A})$ (Lemma G.3), `Lazy-ComBand` no-external-regret guarantees (Theorem G.4),
  and `Swap-ComBand` no-swap-regret guarantees (Theorem G.5) with spanner and anytime
  specializations.
