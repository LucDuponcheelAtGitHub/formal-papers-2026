# Gramian-Informed Framework for Edge Flow Network Analysis Against Nodal Attacks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory in Prasad Vilas Chanekar, Bala Kameshwar Poolla,
and Jorge Cortés, *Gramian-Informed Framework for Edge Flow Network Analysis Against Nodal Attacks*
(`arXiv:2609.06897v1`).

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex`
of Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés, *Gramian-Informed Framework for
Edge Flow Network Analysis Against Nodal Attacks* (`arXiv:2609.06897`).

### 1. Discrete-time impulse-train Gramian matrix $\mathcal{Q}^k$

- **Location**: `main.tex`, Section III-B, Theorem 5 (`\label{thm-first-order-effects-step-discrete}`,
  lines 379–392 and proof lines 408–416).
- **Note**: In the theorem statement, the printed expression for $\mathcal{Q}^k$ reads
  $$
  \mathcal{Q}^k = \mathcal{P}_1^k + \sum_{t=2}^{N}\sum_{p=1}^{t-1}
    \bigl(\mathcal{P}_t^k + A^{t-p}\mathcal{P}_p^k + \mathcal{P}_p^k (A^{t-p})^\top\bigr)
    + \Bigl(\sum_{p=0}^{N} A^p\Bigr)\mathcal{P}_{T-N+1}^k\Bigl(\sum_{p=0}^{N} A^p\Bigr)^\top.
  $$
  Two typographical issues affect this formula relative to the exact sum
  $\sum_{t=1}^{T}(\partial x_i / \partial u)^2$ derived in the proof:
  1. Placing $\mathcal{P}_t^k$ inside the inner sum $\sum_{p=1}^{t-1}$ repeats $\mathcal{P}_t^k$
     a total of $t - 1$ times for each $t \in \{2, \dots, N\}$ instead of once (the proof line 408
     correctly derives $\mathcal{P}_t^k + \sum_{p=1}^{t-1}(A^{t-p}\mathcal{P}_p^k +
     \mathcal{P}_p^k(A^{t-p})^\top)$ for each $t$).
  2. In the tail sum over $t = N + 1, \dots, T$, shifting $t \mapsto t - (N + 1)$ yields $T - N$
     terms indexed by $0, \dots, T - N - 1$, corresponding to the finite-time Gramian
     $\mathcal{P}_{T-N}^k$ rather than $\mathcal{P}_{T-N+1}^k$ (which has $T - N + 1$ terms).
- **Counterexample**: `Papers.arxiv_2609_06897.thm_step_discrete_paper_formula_counterexample`
  in `Papers/arxiv_2609_06897/StepEffects.lean` evaluates both sides on a 2-node directed line
  network with no self-loops and positive edge weight $a_{21} = 1$ (satisfying all standing
  network assumptions), input at node $1$ ($k = 0$), observed node $1$ ($i = 0$), $N = 3$, and
  $T = 4$. The exact sensitivity sum $\sum_{t=1}^{4}(\partial x_0/\partial u)^2$ equals $4$,
  whereas the literal printed formula evaluates to $5$.
- **Formalized statement**: `Papers.arxiv_2609_06897.discStepQ`,
  `Papers.arxiv_2609_06897.sum_sq_deriv_discImpulseTrainState`, and
  `Papers.arxiv_2609_06897.sum_sq_deriv_discImpulseTrainFlow` in
  `Papers/arxiv_2609_06897/StepEffects.lean` prove the exact identity for all $1 \le N \le T$ with
  $$
  \mathcal{Q}^k = \sum_{t=1}^{N}\mathcal{P}_t^k
    + \sum_{t=2}^{N}\sum_{p=1}^{t-1}\bigl(A^{t-p}\mathcal{P}_p^k + \mathcal{P}_p^k(A^{t-p})^\top\bigr)
    + \Bigl(\sum_{p=0}^{N} A^p\Bigr)\mathcal{P}_{T-N}^k\Bigl(\sum_{p=0}^{N} A^p\Bigr)^\top.
  $$

### 2. Outer-sum grouping in continuous-time directed line impulse-train formula

- **Location**: `main.tex`, Section IV-B, Theorem 13
  (`\label{thm-line-network-impulse-train-continuous}`, lines 742–754).
- **Note**: In both parts (i) and (ii), the closing brace of the summand encloses the
  infinite-horizon $\mathcal{W}^k$ term inside the outer sum $\sum_{q=0}^{N-1}$, reading
  $$
  \sum_{q=0}^{N-1}\sum_{f=k}^{i}\sum_{g=k}^{i}
    \Bigl\{[\Phi_q\overline{e}_i]_f[\Phi_q\overline{e}_i]_g[\mathcal{P}_\tau^k]_{fg}
    + [\Phi_N\overline{e}_i]_f[\Phi_N\overline{e}_i]_g\mathcal{W}^k_{fg}\Bigr\}
  $$
  (and analogously with $\mu_q^i, \mu_N^i$ for edge flows). Because the second term does not
  depend on $q$, placing it inside $\sum_{q=0}^{N-1}$ multiplies the infinite-horizon tail
  contribution by $N$ instead of $1$ (in contrast to Section III-B, Theorem 6, where $\Phi_N^\top\mathcal{P}_{T-T_s}^k\Phi_N$
  stands outside $\sum_{q=0}^{N-1}$).
- **Counterexample**:
  `Papers.arxiv_2609_06897.thm_line_impulse_train_continuous_paper_formula_counterexample` in
  `Papers/arxiv_2609_06897/DirectedLineContinuous.lean` evaluates both sides on a 2-node
  continuous-time directed line network with positive edge weight $w_0 = 1$, negative self-loop
  weight $c = -1$, $k = 0$, $i = 0$, $N = 2$, and $\tau = 1$, showing that the exact integral on
  $(0, \infty)$ is strictly smaller than the literal printed expression (differing by one positive
  copy of $([\Phi_2\overline{e}_0]_0)^2 \mathcal{W}^0_{00} > 0$).
- **Formalized statement**: `Papers.arxiv_2609_06897.thm_line_impulse_train_continuous_node` and
  `Papers.arxiv_2609_06897.thm_line_impulse_train_continuous_edge` in
  `Papers/arxiv_2609_06897/DirectedLineContinuous.lean` prove the exact identities with the
  $\mathcal{W}^k$ double sum placed outside $\sum_{q=0}^{N-1}$.

### Note on Boundary Cases

Two piecewise theorem displays omit an equality case that follows from the same formula:
- In `\label{thm-line-network-step-discrete}` part (ii) (`main.tex`, line 565), the third branch
  is printed as $i > k$ rather than $i \ge k$; `Papers.arxiv_2609_06897.discLineStep_flow_tsum_of_le`
  in `Papers/arxiv_2609_06897/DirectedLineDiscreteStep.lean` establishes the formula for all
  $i \ge k$ (including $i = k$, which is also used in Table III of Section V-A).
- In `\label{thm-line-network-impulse-continuous}` part (i) (`main.tex`, line 718), the second
  branch is printed as $i > k$ rather than $i \ge k$;
  `Papers.arxiv_2609_06897.thm_line_impulse_continuous_node` in
  `Papers/arxiv_2609_06897/DirectedLineContinuous.lean` establishes the formula for all $i \ge k$
  (giving $-1/(2c)$ at $i = k$).

## Source & Attribution

- **Title**: Gramian-Informed Framework for Edge Flow Network Analysis Against Nodal Attacks
- **Author(s)**: Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés
- **Copyright**: Copyright © 2026 Prasad Vilas Chanekar, Bala Kameshwar Poolla, and Jorge Cortés
  (retained under the source license; the source preprint also notes a U.S. Government nonexclusive
  license notice in its funding acknowledgment).
- **Source**: [https://arxiv.org/abs/2609.06897](https://arxiv.org/abs/2609.06897)
  (`arXiv:2609.06897`, arXiv `math.OC`, 2026; staged compiled source
  `main.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source material is provided without warranties of any kind;
  see Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2609_06897/`,
  `Papers/arxiv_2609_06897.lean`, and the accompanying `README.md` are an
  AI-generated formalization adapted from the source preprint (translating and formalizing the
  mathematical definitions, theorems, and proofs in Lean 4, with two statement discrepancies
  documented and repaired in `## Formalization Notes`). No endorsement by or affiliation with the original
  authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Every declaration in `Papers.arxiv_2609_06897` is proved `sorry`-free under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no `megatheorem`s, open
  conjectures, or custom axioms are assumed.
- **Coverage**: All analytical definitions, lemmas, theorems, corollaries, and ranking algorithms
  in Sections II, III, IV, and V of `arXiv:2609.06897` are formalized, along with exact symbolic
  evaluations for representative entries of the 7-node directed line network benchmark in Section
  V-A. The MATLAB ODE numerical simulations and randomized experiments on 1000 Erdős–Rényi networks
  in Section V-B are empirical numerical experiments and are outside the formalization scope.
- **Formalization notes**: Two typographical discrepancies in the printed formulas of
  `\label{thm-first-order-effects-step-discrete}` and
  `\label{thm-line-network-impulse-train-continuous}` are refuted with compiling counterexamples
  and proved in amended form; see `## Formalization Notes`.

## Module Overview & Section Mapping

| Module | Paper sections / labels | Main contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2609_06897/Defs.lean` | Sections II, III-A, III-B, IV (`eq-dynamics-whole`, `eq-flow`, `lem-flow-expressions`, `fig-directed-line`, `note1`) | Continuous- and discrete-time LTI network dynamics, edge flow outputs, single-impulse and impulse-train trajectories, accumulated transpose exponential operator $\Phi_q$, and directed line adjacency matrices and path-weight products |
| `Papers/arxiv_2609_06897/Gramians.lean` | Section III-A (`eq-Lyapunov`, `eq-Lyapunov-continuous`, `eq-Lyapunov-discrete`) | Finite- and infinite-horizon discrete- and continuous-time nodal controllability Gramians, convergence $\mathcal{P}_T^k \to \mathcal{W}^k$ under Schur/Hurwitz stability, and Lyapunov equations |
| `Papers/arxiv_2609_06897/ImpulseEffects.lean` | Sections II, III-A (`performance-metrics-inf`, `performance-metrics`, `thm-first-order-effects-impulse`, `corollary-first-order-effects`, `h2-hinf-1`) | Infinite- and finite-horizon $\mathcal{H}_2/\mathcal{H}_\infty/\mathcal{J}_2^f/\mathcal{J}_\infty^f$ performance metrics, first-order state and edge-flow sensitivity identities for impulse inputs (finite and infinite horizon), relative impulse effects, and $\mathcal{J}_2/\mathcal{J}_\infty$ equivalence |
| `Papers/arxiv_2609_06897/StepEffects.lean` | Sections III-B, III-C, V (`thm-first-order-effects-step-discrete`, `thm-first-order-effects-step-continuous`, `re:relative`, `eq:Vulnerability-Matrix`, `alg:validation_a`, `alg:validation_b`) | First-order state and edge-flow sensitivity identities for discrete- and continuous-time impulse-train (step) inputs, Theorem 5 counterexample and repair, relative step effects, absolute and relative Vulnerability Matrices, nodal influence, Algorithms 1–2 with $\kappa = 1$ under $\mathcal{J}_2^f$, and 3-node non-vacuity check |
| `Papers/arxiv_2609_06897/DirectedLineDiscrete.lean` | Sections IV-A, V-A (`IFT-gramian-discrete-line`, `FT-gramian-discrete-line`, `example-7-node`, `table:VM-discrete-impulse`) | Matrix powers, nilpotency, Schur stability, basis actions, closed-form finite and infinite discrete controllability Gramians for directed line networks, Lyapunov equation verification, and 7-node discrete impulse benchmark entries |
| `Papers/arxiv_2609_06897/DirectedLineDiscreteStep.lean` | Sections IV-A, V-A (`thm-line-network-step-discrete`, `table:VM-discrete-step`) | Closed-form discrete-time impulse-train node and edge-flow sensitivity series ($\mathcal{T}_1,\dots,\mathcal{T}_4$ for all $N \in \mathbb{N}$ and $k \le i$) and 7-node discrete step benchmark entries |
| `Papers/arxiv_2609_06897/DirectedLineJordan.lean` | Section IV-B (`lemma-jordan`, `lemma-gramian`, `lemma-vqi`, `vqi-diff`) | Hurwitz stability of `directedLineMatrix` for $c < 0$, Jordan normal form decomposition $A = V J V^{-1}$, explicit matrix exponentials, Gradshteyn–Ryzhik exponential-polynomial integrals, closed-form continuous Gramians, $\Phi_q\overline{e}_i$, and $\mu_q^{i,j}$ |
| `Papers/arxiv_2609_06897/DirectedLineContinuous.lean` | Sections IV-B, V-A (`thm-line-network-impulse-continuous`, `thm-line-network-impulse-train-continuous`, `table:VM-continuous-impulse`) | Closed-form continuous-time impulse and impulse-train sensitivity integrals for nodes and adjacent edges, outer-summation counterexample and repair, and 7-node continuous impulse benchmark entry |
| `Papers/arxiv_2609_06897.lean` | Umbrella export | Public re-export of all eight modules |
