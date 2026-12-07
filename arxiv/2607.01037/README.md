# Formalization of `arXiv:2607.01037v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Quantum-Informed Portfolio Selection: An
End-to-End Pipeline Validated on Trapped-Ion Hardware with Real Market Data* (`arXiv:2607.01037v2`).

All theorems and counterexamples are proved without `sorry` strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external megatheorems
(see [Axioms](#axioms)).

## Scope

This formalization covers all mathematical definitions, algebraic identities, theorems, and
structural graph examples in `paper.tex`:

- **Simplicial-vertex (exposed-corner) reduction and kernelization** (Section III,
  `paper.tex:298-309`; Appendix E.3, `paper.tex:1474`), proved in the reusable library module
  `PaperLib.Combinatorics.SimpleGraph.Chordal.SimplicialReduction`.
- **Sample covariance, normalized correlation matrices, thresholded market graphs, PSP-MIS
  formulation, and Theorem 1 (`theo:bound_risk`)** (Section II, `paper.tex:255-289`; Appendix B,
  `paper.tex:878-935`), including both uniform (`Papers.arxiv_2607_01037.theorem_bound_risk_uniform`)
  and inverse-variance (`Papers.arxiv_2607_01037.theorem_bound_risk_invVar`) portfolio risk upper
  bounds and a concrete positive-definite non-vacuity witness
  (`Papers.arxiv_2607_01037.exists_theorem_bound_risk_witness`).
- **MIS QUBO and QAOA Pauli-$Z$ cost Hamiltonians** (Section II, Eq. (1), `paper.tex:279-282`;
  Section IV, Eq. (4), `paper.tex:717-722`), establishing exact MIS ground-state characterization for
  $U > 1$, non-independent ground-state degeneracy at $U = 1$, and the exact affine-equivalence
  identity under $x_i = (1 - z_i)/2$.
- **Time-to-solution (TTS), optimal TTS (`optTTS`), Jeffreys-cap floor, standalone QAOA
  invariance, and empirical jump-point minimization** (Section IV, `paper.tex:740-773`; Appendix C,
  `paper.tex:937-1004`; Appendix E.2, `paper.tex:1438-1440`, including the exact $2/3$ floor at
  $M = 500$).
- **Frozen-node sampling analysis and Theorem 2 (`theo:prob_frozen`)** (Section III,
  `paper.tex:341-380`; Section IV, `paper.tex:419`; Appendix D, `paper.tex:1005-1117`). As
  documented in [Formalization Notes](#formalization-notes), the literal quantitative lower bounds and uniform-sampling
  identity in Theorem 2 overcount extendable $\mathrm{MIS}-1$ sets whenever two distinct maximum
  independent sets share $|\mathrm{MIS}| - 1$ vertices and state strict `>` where equality can hold.
  We prove public counterexamples refuting the unrepaired literal bounds (including on the
  3-regular simplicial kernel $K_3 \square K_2$, realized explicitly as a thresholded market
  correlation graph: `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_uniform_identity_false`,
  `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_invHardness_bound_false`,
  `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_overcounted_bound_false`,
  `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_disproof_bundle`,
  `Papers.arxiv_2607_01037.exists_theorem_prob_frozen_counterexample`; and on $C_4$:
  `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_strict_ineq_false`) together with the
  sharp repaired versions of Theorem 2 (`Papers.arxiv_2607_01037.theorem_prob_frozen_general`,
  `Papers.arxiv_2607_01037.theorem_prob_frozen_uniform`,
  `Papers.arxiv_2607_01037.theorem_prob_frozen_uniform_invHardness`, their strict `>` variants,
  and the joint non-vacuity witness
  `Papers.arxiv_2607_01037.theorem_prob_frozen_uniform_invHardness_nonvacuous`).
- **Figure 2 illustrative 8-node graph and 6-node kernel (`fig:algo_diagram`)** (Section III,
  `paper.tex:317-338`, `350-360`), verifying the initial simplicial reduction, irreducibility of
  the 6-node kernel, exact MIS/frozen-node counts, second-iteration simplicial resolution to
  $I^* = \{1, 4, 6, 8\}$, and both local-search swap MIS solutions $\{2, 4, 6, 8\}$ and
  $\{1, 4, 7, 8\}$.

Sections reporting experimental trapped-ion hardware/emulator measurements, bootstrap plots, OLS
regression tables, simulated-annealing benchmarks, glossary tables, author contributions, and
disclaimers (Sections III–V prose, Tables 1–4, Appendix A, and Appendix E numerical benchmarks)
are empirical or narrative and carry no additional formal theorem obligations.

## Module Map

- `Papers/arxiv_2607_01037.lean`: public entry point re-exporting all paper modules.
- `Papers/arxiv_2607_01037/MarketGraph.lean`: sample covariance, correlation matrix, market graph,
  PSP-MIS equivalence, monotonicity in $\lambda$, Theorem 1 (`theo:bound_risk`), and positive-definite
  non-vacuity witness.
- `Papers/arxiv_2607_01037/QaoaAndTts.lean`: QUBO Hamiltonian, QAOA cost Hamiltonian equivalence,
  TTS/optTTS analysis, Jeffreys-cap floor, standalone QAOA invariance, and empirical CDF jump-point
  reduction.
- `Papers/arxiv_2607_01037/FrozenNodes.lean`: ground-truth in-set/out-set frozen nodes, degeneracy
  and hardness $\mathbb{H}$, exact combinatorics of extendable $\mathrm{MIS}-1$ sets, `PMF`
  decompositions, and the sharply repaired Theorem 2 (`theo:prob_frozen`).
- `Papers/arxiv_2607_01037/ExamplesAndErrata.lean`: public counterexamples for literal Theorem 2 on
  $K_3 \square K_2$ and $C_4$, joint non-vacuity of repaired Theorem 2, and full verification of the
  Figure 2 illustrative graph and qReduMIS trace.
- `PaperLib/Combinatorics/SimpleGraph/Chordal/SimplicialReduction.lean`: reusable
  paper-independent simplicial-vertex reduction and kernelization theory for finite simple graphs.

## Source & Attribution

- **Title**: *Quantum-Informed Portfolio Selection: An End-to-End Pipeline Validated on Trapped-Ion Hardware with Real Market Data*
- **Author(s)**: Romina Yalovetzky, Martin J. A. Schuetz, Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist, Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter
- **Copyright**: Copyright © 2026 Romina Yalovetzky, Martin J. A. Schuetz, Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond, Shauna Sahay, Kishore Perla, Ruben S. Andrist, Grant Salton, Helmut G. Katzgraber, Roger Bongiovanni, Niraj Kumar, Rob Otter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01037 (`arXiv:2607.01037v2`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

Source: Romina Yalovetzky, Martin J. A. Schuetz, Zichang He, Jiayu Shen, Yue Sun, Rudy Raymond,
Shauna Sahay, Kishore Perla, Ruben S. Andrist, Grant Salton, Helmut G. Katzgraber, Roger
Bongiovanni, Niraj Kumar, and Rob Otter, *Quantum-Informed Portfolio Selection: An End-to-End
Pipeline Validated on Trapped-Ion Hardware with Real Market Data*, `arXiv:2607.01037v2`
(`paper.tex`).

### 1. Overcounting of extendable $\mathrm{MIS}-1$ independent sets in Theorem 2 (`theo:prob_frozen`)

- **Source location**: `paper.tex:1012-1030` (Theorem 2, first displayed inequality and Eq. (17)),
  and proof steps `paper.tex:1077`, `1091`, `1100`.
- **Discrepancy**: Theorem 2 defines the extendable $\mathrm{MIS}-1$ independent sets as those
  obtained by deleting one vertex $n$ from some maximum independent set $\mathrm{MIS}_i$, and writes
  \[
    P_{\mathrm{MIS} \setminus \{n\} \mid \mathrm{MIS}-1}
      = \sum_{i, n} P_{\mathrm{MIS}_i \setminus \{n\} \mid \mathrm{MIS}-1}
  \]
  and, under uniform sampling over independent sets of size $|\mathrm{MIS}| - 1$, equates this
  probability to
  \[
    \frac{\mathcal{D}_{\mathrm{MIS}} |\mathrm{MIS}|}{\mathcal{D}_{\mathrm{MIS}-1}}
      = \frac{1}{\mathbb{H}},
  \]
  substituting this factor into both displayed lower bounds on $\Pr(\mathcal{F})$. However, when
  two distinct maximum independent sets $M_1 \neq M_2$ share $|\mathrm{MIS}| - 1$ vertices (so
  $M_1 \setminus \{u\} = M_2 \setminus \{v\}$ for some $u \in M_1$, $v \in M_2$), the same
  extendable $\mathrm{MIS}-1$ set is counted multiple times in $\sum_{i,n}$ and in
  $\mathcal{D}_{\mathrm{MIS}} |\mathrm{MIS}|$. (For example, even on the 6-node kernel $\mathcal{K}$
  of Figure 2, $\{4, 6, 8\} \setminus \{6\} = \{4, 8\} = \{4, 7, 8\} \setminus \{7\}$, so only
  $5$ distinct extendable size-$2$ independent sets exist rather than
  $\mathcal{D}_{\mathrm{MIS}} |\mathrm{MIS}| = 6$; formalized in
  `Papers.arxiv_2607_01037.fig2Kernel6_extendable_card`.)
  When the average number of MIS extensions per size-$(|\mathrm{MIS}| - 1)$ independent set
  exceeds $1$, we have $1 / \mathbb{H} > 1$, and both displayed right-hand sides can exceed $1 \ge
  \Pr(\mathcal{F})$, refuting the inequalities even in non-strict ($\ge$) form.
- **Formal counterexample (under standard Lean axioms)**: On the 6-vertex triangular prism
  $K_3 \square K_2$ (`Papers.arxiv_2607_01037.triangularPrismGraph`), which is simultaneously
  3-regular (`triangularPrismGraph_regular`), an irreducible simplicial kernel
  (`triangularPrismGraph_isSimplicialKernel`), and the exact thresholded market correlation graph
  of the strictly positive-definite covariance matrix $\Sigma = I + \frac{1}{3} A$ at threshold
  $\lambda = 1/6 \in [0, 1]$ (`covMarketGraph_triangularPrismCov_eq`), we have
  $|\mathrm{MIS}| = 2$, $\mathcal{D}_{\mathrm{MIS}} = 6$, $\mathcal{D}_{\mathrm{MIS}-1} = 6$,
  $|\mathcal{E}_{\mathrm{MIS}-1}| = 6$, and $1/\mathbb{H} = 2$. Under the distribution
  `Papers.arxiv_2607_01037.triangularPrismPMF` (supported on independent sets, uniform on every
  size class, with $P_{\mathrm{MIS}} = 1/3 \in (0, 1)$ and $P_{\mathrm{MIS}-1 \mid \mathrm{non\text{-}MIS}} = 1$),
  $\Pr(\mathcal{F}) = 1$ while both literal right-hand sides equal
  $1/3 + 2 \cdot 1 \cdot (2/3) = 5/3 > 1$:
  - `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_uniform_identity_false` ($1 \neq 2$),
  - `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_invHardness_bound_false`,
  - `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_overcounted_bound_false`,
  - `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_disproof_bundle`.
- **Sharp repair**: Replace the overcounted sum with the deduplicated probability
  $P(\mathcal{E}_{\mathrm{MIS}-1} \mid \mathrm{MIS}-1)$ of the set
  $\mathcal{E}_{\mathrm{MIS}-1} = \{I \in \mathcal{I}_{|\mathrm{MIS}| - 1} \mid \exists M \in \mathcal{M},\; I \subseteq M\}$
  (`Papers.arxiv_2607_01037.theorem_prob_frozen_general`), which under uniform sampling equals
  $|\mathcal{E}_{\mathrm{MIS}-1}| / \mathcal{D}_{\mathrm{MIS}-1} \le 1 / \mathbb{H}$
  (`Papers.arxiv_2607_01037.theorem_prob_frozen_uniform`,
  `Papers.arxiv_2607_01037.extendableFraction_le_invHardnessParam`). Equality
  $|\mathcal{E}_{\mathrm{MIS}-1}| / \mathcal{D}_{\mathrm{MIS}-1} = 1 / \mathbb{H}$ holds if and
  only if every pair of distinct maximum independent sets satisfies
  $|M_1 \cap M_2| \le |\mathrm{MIS}| - 2$
  (`Papers.arxiv_2607_01037.card_extendableMisSubOne_eq_iff`), under which the $1/\mathbb{H}$
  bound holds (`Papers.arxiv_2607_01037.theorem_prob_frozen_uniform_invHardness`).

### 2. Strict inequality (`>`) versus non-strict inequality (`≥`) and boundary conditions in Theorem 2 (`theo:prob_frozen`)

- **Source location**: `paper.tex:1016`, `1024`, `1029`, `1044`, `1083`, `1100`.
- **Discrepancy**: Theorem 2 states strict inequalities (`>`) without requiring that the discarded
  non-MIS contributions (non-extendable $\mathrm{MIS}-1$ sets intersecting $\mathcal{F}$ or
  $\mathrm{MIS}-i$ sets with $i \ge 2$ intersecting $\mathcal{F}$) carry strictly positive
  probability, and omits the hypotheses $|\mathrm{MIS}| \ge 2$ (needed so that
  $\mathrm{MIS} \setminus \{n\}$ is nonempty and $\Pr(\mathcal{F} \mid \mathrm{MIS} \setminus \{n\}) = 1$)
  and $P_{\mathrm{MIS}} < 1$ (noted inside the proof at `paper.tex:1041`, `1094` but omitted from
  the theorem statement). Even when there is zero overcounting, $|\mathrm{MIS}| \ge 2$, and
  $0 < P_{\mathrm{MIS}} < 1$, equality can hold in Eq. (17).
- **Formal counterexample (under standard Lean axioms)**: On the 4-cycle `cycleGraph 4`
  (a simplicial kernel with $|\mathrm{MIS}| = 2$, $\mathcal{D}_{\mathrm{MIS}} = 2$,
  $\mathcal{D}_{\mathrm{MIS}-1} = 4$, no codimension-$1$ MIS overlap, and $1/\mathbb{H} = 1$), the
  distribution `Papers.arxiv_2607_01037.cycleGraphFourPMF` ($P_{\mathrm{MIS}} = 1/2$,
  $P_{\mathrm{MIS}-1} = 1/2$, uniform on every size class) yields $\Pr(\mathcal{F}) = 1$ and
  right-hand side $1/2 + 1 \cdot 1 \cdot (1/2) = 1$, refuting the strict inequality `>`:
  - `Papers.arxiv_2607_01037.errata_theorem_prob_frozen_strict_ineq_false`.
- **Sharp repair**: State the general, uniform, and non-overlapping $1/\mathbb{H}$ lower bounds with
  non-strict `≥` under $|\mathrm{MIS}| \ge 2$, $P_{\mathrm{MIS}} < 1$, and $P_{\mathrm{MIS}-1} > 0$,
  together with strict `>` variants whenever the discarded non-MIS terms contribute strictly
  positively (`Papers.arxiv_2607_01037.theorem_prob_frozen_general_strict`,
  `Papers.arxiv_2607_01037.theorem_prob_frozen_uniform_strict`,
  `Papers.arxiv_2607_01037.theorem_prob_frozen_uniform_invHardness_strict`, and
  `Papers.arxiv_2607_01037.probMIS_lt_frozenSamplingProb_iff`).
