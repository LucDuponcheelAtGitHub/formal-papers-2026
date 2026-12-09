# Formalization of `arXiv:2607.19651v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Felipe Penafiel and Kádmo Laxa, *"Metastability and phase transition in a social network model with multiple opinions"* (`arXiv:2607.19651v1`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Metastability and phase transition in a social network model with multiple opinions*
- **Author(s)**: Felipe Penafiel, Kádmo Laxa
- **Copyright**: Copyright © 2026 Felipe Penafiel, Kádmo Laxa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19651v1 (`arXiv:2607.19651v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Map

Package modules: [`Papers/arxiv_2607_19651/`](Papers/arxiv_2607_19651/), exposing `namespace Papers.arxiv_2607_19651`.

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2607_19651/Defs.lean) | Social pressure operators (`piOp`, `biasOp`), norms (`rowNorm`, `minRowNorm`, `maxEntry`), macroscopic observables (`publicOpinion`, `actorTrust`), unbiased/biased state spaces, ladder sets, consensus sets, `hatLadderSet`, `extendedConsensusSet`, `stSet`, `BNSet` |
| [`Process.lean`](Papers/arxiv_2607_19651/Process.lean) | `UnbiasedState`/`BiasedState` subtypes, Markov jump processes (`unbiasedProcess`, `biasedProcess`), greedy/near-greedy events (`greedyEvent`, `nearGreedyEvent`), `zetaBeta`, `zetaAlphaBeta`, permutation symmetry, unbiased trust/opinion remarks |
| [`KacBounds.lean`](Papers/arxiv_2607_19651/KacBounds.lean) | Mark-path lower bounds, Kac invariant-measure upper bounds (`kac_notMem_invariant_le`), hitting-time asymptotics |
| [`ExitSandwich.lean`](Papers/arxiv_2607_19651/ExitSandwich.lean) | General countable-state Markov jump exit-time sandwich (`markJump_basin_sandwich_evamonm`), tail bounds from prefix mark events |
| [`GreedyDynamics.lean`](Papers/arxiv_2607_19651/GreedyDynamics.lean) | Unbiased `prop1`–`prop4`, `remark_bernoulli`, `appendix_lemma1`, `appendix_lemma2_nonvacuous`, `appendix_lemma2_false` |
| [`BiasedGreedyDynamics.lean`](Papers/arxiv_2607_19651/BiasedGreedyDynamics.lean) | Biased `prop1_alpha`, `prop1_2`–`prop4_2`, `bernoulli_zetaAlphaBeta`, jump-rate lower bound (`rem_jumpratelowerboundalpha{_row,_row_sharp,}`) |
| [`PhaseTransition.lean`](Papers/arxiv_2607_19651/PhaseTransition.lean) | Non-invariance counterexample (`literalBiasedStateSpace_not_invariant`), `rem_Salphaproperties`, `theorem_1_alpha`, `prop1_teo4`, `prop2_teo4`, `theorem_4_part1` |
| [`UnbiasedExistence.lean`](Papers/arxiv_2607_19651/UnbiasedExistence.lean) | Unbiased non-explosivity & unique invariant measure (`theorem_1`), `remark_hatladder`, `theo2prop1`, `theo2coro1` |
| [`UnbiasedConcentration.lean`](Papers/arxiv_2607_19651/UnbiasedConcentration.lean) | `theorem_2_part1`, `theorem_2_part2`, disproof & coupled repair of Corollary 11 (`theo2coro2_literal_false`, `theo2coro2_repaired`) |
| [`UnbiasedExitBounds.lean`](Papers/arxiv_2607_19651/UnbiasedExitBounds.lean) | `theo2rem1`, calibrated scale `cBeta`, `prop_evamonm`, `theo3lemm1` |
| [`UnbiasedMetastability.lean`](Papers/arxiv_2607_19651/UnbiasedMetastability.lean) | `theo3lemm2`, `theo3coro2`, `theorem_3` |
| [`BiasedExistence.lean`](Papers/arxiv_2607_19651/BiasedExistence.lean) | Subcritical biased non-explosivity & unique invariant measure (`theorem_1_2`), `remark_biased_hatladder`, `theo2prop1_2` |
| [`BiasedConcentration.lean`](Papers/arxiv_2607_19651/BiasedConcentration.lean) | `theorem_2_2_part1`, `theorem_2_2_part2` |
| [`BiasedMetastability.lean`](Papers/arxiv_2607_19651/BiasedMetastability.lean) | `theo3lemm1_2`, `theo3lemm2_2`, `cAlphaBeta`, `theo3coro2_2`, `theorem_3_2` |
| [`Theorem4.lean`](Papers/arxiv_2607_19651/Theorem4.lean) | Exact $\alpha = 0$ coupling (`toUnbiasedZero`, `theorem_1_zero`–`theorem_3_zero`), `Exp(1)` distribution convergence (`theorem_3_tendsto_exp`), full two-regime `theorem_4`, and high-bias remarks ($\alpha > 1/(M-1)$ and $\alpha \ge 1 + 1/(M-1)$) |

## Source Coverage

Every definition, lemma, proposition, theorem, corollary, and mathematical remark in the compiled source `Penafiel_Laxa_arxiv.tex` is formalized under standard Lean axioms:

| Source Item | Source Location | Lean Declaration(s) |
| :--- | :--- | :--- |
| Unbiased model, operators, generator | §2, L87–121 | `piOp`, `unbiasedStateSpace`, `unbiasedProcess` |
| `Theorem 1` (Existence & uniqueness) | §2, L123–130 | `theorem_1` |
| Ladder sets $\mathcal{L}^o$, $\mathcal{L}$ (Definition 1) | §2, L136–143 | `ladderSet`, `totalLadderSet` |
| `Theorem 2` (Concentration of $\mu^\beta$) | §2, L151–158 | `theorem_2_part1`, `theorem_2_part2` |
| Consensus sets $\mathcal{C}^o$, $\mathcal{C}^{-o}$ (Definition 2, Eq. (4)) | §2, L162–173 | `consensusSet`, `otherConsensusSet` |
| `Theorem 3` (Metastability) & `Exp(1)` corollary | §2, L177–190 | `theorem_3`, `theorem_3_tendsto_exp` |
| Biased model & state space Eq. (6), Remark 1 | §3, L192–214 | `biasOp`, `literalBiasedStateSpace`, `biasedStateSpace`, `rem_Salphaproperties` |
| `Theorem 4` (Phase transition) | §3, L242–250 | `theorem_4_part1`, `theorem_1_zero`–`theorem_3_zero`, `theorem_4` |
| High-bias remarks ($\alpha > \frac{1}{M-1}$, $\alpha \ge 1 + \frac{1}{M-1}$) | §3–§4, L254–255, L292 | `biasOp_gt_of_gt_inv_sub`, `biasedStateSpace_pos_of_gt_inv_sub`, `biasedConsensusSet_eq_empty_of_gt_inv_sub`, `biasOp_offOpinion_ge_of_ge_one_add` |
| Macroscopic observables & $\alpha = 0$ remarks | §4, L271–313 | `publicOpinion`, `actorTrust`, `actorTrust_unbiased`, `publicOpinion_sum_unbiased` |
| `prop1`, `prop2`, `prop3`, `prop4`, `remark:bernoulli` | §5, L333–430 | `prop1`, `prop2`, `prop3`, `prop4`, `remark_bernoulli` |
| `def:hatladder`, `rem:hatladder`, `theo2prop1`, `theo2coro1` | §5.2, L536–588 | `hatLadderSet`, `remark_hatladder`, `theo2prop1`, `theo2coro1` |
| `theo2coro2`, `theo2rem1` | §5.2, L652–669 | `theo2coro2_literal_false`, `theo2coro2_repaired`, `theo2rem1` |
| `prop:evamonm`, `theo3lemm1`, `theo3lemm2`, `theo3coro2` | §5.3 & App. B, L683–769, L1134–1213 | `prop_evamonm`, `theo3lemm1`, `theo3lemm2`, `theo3coro2` |
| `Theorem 1_alpha`, `prop1_teo4`, `prop2_teo4` | §5.4, L800–929 | `theorem_1_alpha`, `prop1_teo4`, `prop2_teo4` |
| $\mathcal{S}^o$, `appendix_lemma1`, `appendix_lemma2` | App. A, L1021–1118 | `stSet`, `appendix_lemma1`, `appendix_lemma2_nonvacuous`, `appendix_lemma2_false` |
| `prop1_2`–`prop4_2`, `Theorem 1_2`, `remark_biased_hatladder`, `theo2prop1_2`, `rem:jumpratelowerboundalpha`, `Theorem 2_2`, `theo3lemm1_2`, `theo3lemm2_2`, `theo3coro2_2`, `Theorem 3_2` | App. C, L1214–1389 | `prop1_2`–`prop4_2`, `theorem_1_2`, `remark_biased_hatladder`, `theo2prop1_2`, `rem_jumpratelowerboundalpha`, `theorem_2_2_part1`, `theorem_2_2_part2`, `theo3lemm1_2`, `theo3lemm2_2`, `theo3coro2_2`, `theorem_3_2` |

The four figures in §4 (`fig:fig1`, `metastableConsensusM=4`, `fig:lossofconsensus`, `fig:lossoftrust`) are visual illustrations / simulation plots without separate theorem claims; the mathematical definitions and remarks accompanying them (`publicOpinion`, `actorTrust`, zero-trust invariance for $\alpha = 0$, and the high-bias regimes) are formalized.

## Formalization Notes

Source: Felipe Penafiel and Kádmo Laxa, *"Metastability and phase transition in a social network model with multiple opinions"*, `arXiv:2607.19651v1` (`Penafiel_Laxa_arxiv.tex`).

Three source discrepancies were identified, refuted by standard-Lean-axioms counterexamples, and sharply repaired so that all downstream results hold in full:

1. **Eq. (6) & Remark 1**: The literal constraint $\sum_a n_a \ge N(N-1)/2$ is not closed under `biasOp` (`literalBiasedStateSpace_not_invariant`), and $0 \in \mathcal{S}^0$ when $\alpha = 0$. Enforcing distinctness of expression totals $n_a$ (`biasedStateSpace`) restores full invariance and all properties (with $0 \notin \mathcal{S}^\alpha$ for $\alpha \neq 0$).
2. **Corollary 11**: False literally for independent $\tau \sim \mathrm{Exp}(MN)$ (`theo2coro2_literal_false`, limit $\ge 1/2$); repaired by coupling $\tau = T_1^{\beta,0}$ (`theo2coro2_repaired`, `theo2coro2_repaired_add_le`).
3. **Appendix Lemma 20**: Refuted from a $3 \times 4$ state in $\mathcal{S}^0$ (`appendix_lemma2_false`); `prop3` and `prop3_2` are proved unconditionally from `appendix_lemma1` and an `offColMax` Lyapunov argument.

(Throughout the formalization, including `prop_evamonm`, the ambient opinion-count guard $2 \le M$ implicitly required by $\frac{1}{M-1}$ is made explicit; in `prop_evamonm`, $\beta_0$ is quantified prior to $(K, \theta)$ so $\beta_0$ is independent of $(K, \theta)$, matching Proposition 12.)

---

### 1. Communication-Biased State Space $\mathcal{S}^\alpha$ (Eq. (6), `Penafiel_Laxa_arxiv.tex:206–214`, Remark 1)

#### Statement in Source
Equation (6) defines $\mathcal{S}^\alpha$ (`Papers.arxiv_2607_19651.literalBiasedStateSpace`) by requiring $\min_{a \in \mathcal{A}} \|u_a\| = 0$, a vector $(n_a)_{a \in \mathcal{A}}$ of nonnegative integers with $\sum_{a \in \mathcal{A}} n_a \ge \frac{N(N-1)}{2}$, and counts $(c_{a,o})_{a \in \mathcal{A}, o \in \mathcal{O}}$ with $\sum_{o \in \mathcal{O}} c_{a,o} = n_a$ and
$$u_{a,o} = c_{a,o}\left(1 + \frac{1}{M-1} - \alpha\right) - \left(\frac{1}{M-1} - \alpha\right) n_a.$$
Remark 1 (`Penafiel_Laxa_arxiv.tex:212–214`) states that $\mathcal{S}^\alpha$ is closed under every $\pi_\alpha^{a,o}$ and that $0 \notin \mathcal{S}^\alpha$ (without explicitly restricting to $\alpha \neq 0$).

#### Discrepancy
1. **Non-invariance under $\pi_\alpha^{a,o}$**: The total-sum inequality $\sum_a n_a \ge N(N-1)/2$ alone does not rule out repeated counts $n_a = n_b$ for $a \neq b$. For $N = 3$, $M = 2$, and any $\alpha \neq 0$, the matrix $u$ with expression-count rows $(0,0), (0,0), (3,0)$ has $n = (0, 0, 3)$ (sum $3 = N(N-1)/2$) and a zero row, so $u \in \mathcal{S}^\alpha_{\mathrm{lit}}$; however, $\pi_\alpha^{2,0}(u)$ (actor $3$ in 1-based indexing) has expression-count sums $n' = (1, 1, 0)$ with $\sum_a n'_a = 2 < 3$, so $\pi_\alpha^{2,0}(u) \notin \mathcal{S}^\alpha_{\mathrm{lit}}$.
2. **Zero matrix at $\alpha = 0$**: At $\alpha = 0$, $u_{a,p} = c_{a,p} \frac{M}{M-1} - \frac{1}{M-1} n_a$ vanishes whenever all $M$ opinions are heard equally ($c_{a,p} = k_a$ for every $p$, $n_a = M k_a$). Setting $k_a = a - 1$ (or $(0, 0, 3)$ in `literalBiasedStateSpace`) produces the zero matrix $0 \in \mathcal{S}^0$.

#### Lean Formalization & Sharp Repair
- **Disproofs**:
  - `Papers.arxiv_2607_19651.literalBiasedStateSpace_not_invariant`: for every $\alpha \neq 0$, exhibits $u \in \text{literalBiasedStateSpace } 3\; 2\; \alpha$ with $\text{biasOp } \alpha\; 2\; 0\; u \notin \text{literalBiasedStateSpace } 3\; 2\; \alpha$.
  - `Papers.arxiv_2607_19651.zero_mem_literalBiasedStateSpace_zero` and `Papers.arxiv_2607_19651.zero_mem_biasedStateSpace_zero_gen`: show $0 \in \mathcal{S}^0$ when $\alpha = 0$.
- **Sharp repair**: `Papers.arxiv_2607_19651.biasedStateSpace` enforces the pairwise distinctness of $(n_a)_{a \in \mathcal{A}}$ (`Function.Injective (fun a ↦ ∑ p, c a p)`, matching the informal derivation $0 + 1 + \dots + (N-1) = N(N-1)/2$ at `Penafiel_Laxa_arxiv.tex:205`) together with at least one zero-count actor ($\exists a_0, \sum_p c_{a_0,p} = 0$). Under this definition:
  - `biasedStateSpace N M α ⊆ literalBiasedStateSpace N M α` (`biasedStateSpace_subset_literal`);
  - `biasedStateSpace N M α` is strictly invariant under all `biasOp α a o` (`biasOp_mem_biasedStateSpace`);
  - all properties of Remark 1 hold (`rem_Salphaproperties`), with $0 \notin \mathcal{S}^\alpha$ scoped to $\alpha \neq 0$ (`biasedStateSpace_zero_notin`), and the $\alpha = 0$ process maps faithfully into `unbiasedStateSpace N M` (`toUnbiasedZero`);
  - all downstream biased theorems (`theorem_1_alpha`, `prop1_teo4`, `prop2_teo4`, `theorem_1_2`, `theorem_2_2_part1`, `theorem_2_2_part2`, `theorem_3_2`, and `theorem_4`) hold on `biasedStateSpace N M α`.

---

### 2. Independent vs. Coupled $\tau$ in Corollary 11 (`Penafiel_Laxa_arxiv.tex:652–658`)

#### Statement in Source
Corollary 11 states that for any fixed $\delta > 0$,
$$\lim_{\beta \to +\infty} \mathbb{P}\!\left(R^{\beta,0}(\mathcal{L}) > \tau + e^{-\frac{\beta}{M-1}(1-\delta)}\right) = 0,$$
where the proof introduces $\tau \sim \mathrm{Exp}(MN)$ with mean $\frac{1}{MN}$ to bridge from time $0$ (starting at $u = 0$) to the first jump time $T_1^{\beta,0}$.

#### Discrepancy
If $\tau \sim \mathrm{Exp}(MN)$ is taken independent of $(U_t^{\beta,0})_{t \ge 0}$, then for $N \ge 3$ and $M \ge 2$ the zero matrix does not belong to $\mathcal{L}$, so $R^{\beta,0}(\mathcal{L}) \ge T_1^{\beta,0}$ where $T_1^{\beta,0} \sim \mathrm{Exp}(MN)$ is independent of $\tau$. Consequently, for all $\beta \ge 0$ and $\delta > 0$,
$$\mathbb{P}\!\left(R^{\beta,0}(\mathcal{L}) > \tau + e^{-\frac{\beta}{M-1}(1-\delta)}\right) \ge \mathbb{P}\!\left(T_1^{\beta,0} > \tau + e^{-\frac{\beta}{M-1}(1-\delta)}\right) = \frac{1}{2} \exp\!\left(-MN e^{-\frac{\beta}{M-1}(1-\delta)}\right).$$
For $0 < \delta < 1$, the right-hand side converges to $1/2 \neq 0$ as $\beta \to +\infty$.

#### Lean Formalization & Sharp Repair
- **Disproofs**:
  - `Papers.arxiv_2607_19651.theo2coro2_independent_lower`: proves the $\frac{1}{2} \exp(-MN e^{-\frac{\beta}{M-1}(1-\delta)})$ lower bound on the product space with independent `expMeasure ((M : ℝ) * N)`.
  - `Papers.arxiv_2607_19651.theo2coro2_independent_false` and `Papers.arxiv_2607_19651.theo2coro2_literal_false`: refute convergence to $0$ under an independent $\tau \sim \mathrm{Exp}(MN)$.
- **Sharp repair**: Coupling $\tau = T_1^{\beta,0}$ (`jumpTime (unbiasedZero N M) ω 1`), which satisfies `HasLaw _ (expMeasure (M * N))` (`hasLaw_unbiasedZero_jumpTime_one`), makes the strong-Markov decomposition after step $1$ exact: `Papers.arxiv_2607_19651.theo2coro2_repaired` proves the limit is $0$ for every $\delta > 0$, and `Papers.arxiv_2607_19651.theo2coro2_repaired_add_le` proves the deterministic-shift domination bound $\mathbb{P}(R^{\beta,0}(\mathcal{L}) > s + t) \le e^{-MNs} + \sup_{u \neq 0} \mathbb{P}(R^{\beta,u}(\mathcal{L}) > t)$ used in `theo3lemm1`, `theorem_3`, and `theorem_4`.

---

### 3. Appendix Lemma 20 (`Penafiel_Laxa_arxiv.tex:1085–1091`)

#### Statement in Source
For any $o \in \mathcal{O}$ and any $u \in \mathcal{S}^o$ (with parameter $n(u) \in \{1, \dots, N-1\}$ defined in `Penafiel_Laxa_arxiv.tex:1021–1034`), Lemma 20 asserts that the event $\bigcap_{j=1}^{(M-1)(n(u)+1)-1} \xi_j^u$ implies $\tilde{U}_{(M-1)(n(u)+1)-1}^{\beta,u} \in \mathcal{C}^o$.

#### Discrepancy
Starting from $u \in \mathcal{S}^o$, only one zero-entry actor (not yet among the $n(u)$ stabilized actors) is guaranteed to have all off-$o$ entries $\le 0$; the remaining non-$o$-dominated actors can have strictly positive entries in an opinion $p \neq o$ larger than every entry in column $o$ (or reach a maximum in column $p$ after an early expression of $o$). On a $(M-1)(n(u)+1)-1$-step greedy trajectory, actors outside $o$ can take repeated greedy steps on $p \neq o$ and reach $\mathcal{L}^p \subset \mathcal{C}^p$, which is disjoint from $\mathcal{C}^o$.

Explicitly, for $N = 3$, $M = 4$, and $o = 0$ (1-based opinion $1$):
$$u = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 5/3 & -1/3 & -2/3 & -2/3 \\ -4 & 4/3 & 4/3 & 4/3 \end{pmatrix} \in \mathcal{S}^0 \quad (n(u) = 1,\; r = 2/3),$$
with $(M-1)(n(u)+1)-1 = 5$. The 5-step mark sequence $(1,0), (2,1), (1,1), (0,1), (2,1)$ is greedy at every step, has strictly positive probability, and finishes at
$$\tilde{U}_5^{\beta,u} = \begin{pmatrix} -1/3 & 1 & -1/3 & -1/3 \\ -2/3 & 2 & -2/3 & -2/3 \\ 0 & 0 & 0 & 0 \end{pmatrix} \in \mathcal{L}^1 \subset \mathcal{C}^1,$$
which is disjoint from $\mathcal{C}^0$.

#### Lean Formalization & Downstream Repair
- **Disproofs**:
  - `Papers.arxiv_2607_19651.appendix_lemma2_nonvacuous`: verifies `appendixLemma2Counterexample.val ∈ stSet 3 4 0` with witness $r = 2/3, n = 1, a_0 = 1$.
  - `Papers.arxiv_2607_19651.appendix_lemma2_false`: proves under standard Lean axioms that the intersection of the $5$ greedy events with $\{\tilde{U}_5^{\beta,u} \notin \mathcal{C}^0\}$ has strictly positive probability for all $\beta \in \mathbb{R}$.
- **Downstream completion**: The paper applies Lemma 20 only inside Appendix A (`Penafiel_Laxa_arxiv.tex:1120–1132`) to prove Proposition 7 (`Penafiel_Laxa_arxiv.tex:380–386`). In `GreedyDynamics.lean`, `Papers.arxiv_2607_19651.prop3` (and `prop3_2` in `BiasedGreedyDynamics.lean`) is proved directly and unconditionally from `appendix_lemma1` (`unbiasedLadder_greedy_closed` plus an `offColMax` descent analysis), so `prop3`, `prop4`, and all downstream concentration and metastability results hold without modification.

## Related formalizations

- [https://github.com/FelipePenafiel/social_network_lean](https://github.com/FelipePenafiel/social_network_lean) — Independent Lean 4 formalization referencing arXiv:2607.19651.
