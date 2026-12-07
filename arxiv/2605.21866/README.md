# Graphs from Quadratic Forms and Vector Spaces over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in `arXiv:2605.21866v1`.

## Formalization Notes

The notes below record the edge-case statement clarifications and repairs encountered while formalizing Jean Godard and Lucas Reis, *"Graphs from quadratic forms and vector spaces over finite fields"*, `arXiv:2605.21866v1` (`godard-reis.tex`).

### 1. Proposition 3.1 (`godard-reis.tex`, lines 258–260): Singleton Maximal Cliques Outside $C_V$

- **Compiled source statement (`arXiv:2605.21866v1`, Section 3, Proposition 3.1, lines 258–260)**:
  > Let $V \subsetneq \mathbb{F}_{q^n}$ be a proper $\mathbb{F}_q$-vector subspace and let $S_V$ be the set of squares in $V$. If $S_V = \{0\}$, then $\omega(Q_+, V) = 2$ and $\Gamma(Q_+, V)$ is triangle-free. Otherwise, the set $C_V := \{u \in \mathbb{F}_{q^n} : u^2 \in S_V\}$ induces a maximal clique in $\Gamma(Q_+, V)$ of size at least $3$, and every other maximal clique of this graph has size $2$.

- **Note**:
  The proof of Proposition 3.1 accurately establishes that every clique of size at least $3$ in $\Gamma(Q_+, V)$ is contained in $C_V$, so every maximal clique $M \neq C_V$ has size *at most* $2$. However, such a maximal clique $M \neq C_V$ has size $2$ if and only if its vertices lie on at least one edge; if a vertex $x \in \mathbb{F}_{q^n} \setminus C_V$ has no neighbors in $\Gamma(Q_+, V)$ (which occurs precisely when the affine coset $-x^2 + V$ contains no squares of $\mathbb{F}_{q^n}$), then $\{x\}$ is itself a maximal clique of size $1 \neq 2$. This singleton-clique phenomenon does not affect Theorem 1.3`(i)`–`(ii)` or Eq. `(1)` when $V \neq \{0\}$, because $|C_V| \ge 3 > 2 > 1$ whenever $S_V \neq \{0\}$.

- **Counterexample under all standing and local assumptions (`Papers.arxiv_2605_21866.QuadraticSubspaceGraph.prop_QPlus_isolated_maximal_clique_counterexample` in `Papers/arxiv_2605_21866/PlusMinusGraphs.lean`)**:
  Take $q = 3$ ($F = \mathbb{F}_3$), $n = 3 \ge 2$, $E = \mathbb{F}_3[T] / (T^3 - T + 1) \cong \mathbb{F}_{27}$ with root $t = \overline{T}$, and the proper nonzero $\mathbb{F}_3$-subspace $V = \mathbb{F}_3 \cdot 1 \subsetneq E$ ($\dim_{\mathbb{F}_3} V = 1$, $\# V = 3$, $S_V = \{0, 1\} \neq \{0\}$, $C_V = \{0, 1, -1\}$ of size $3$). For $x = 1 + t^2 \in E \setminus C_V$, one has $-x^2 = t - 1 \in t + \mathbb{F}_3$. Every element $u = t + c$ ($c \in \mathbb{F}_3$) satisfies $u^3 - u = -1$, hence $u^{(27 - 1)/2} = u^{13} = u \cdot u^3 \cdot u^9 = u (u - 1)(u + 1) = -1 \neq 1$, so $-x^2 + V$ contains no squares in $E$. Consequently $x$ has degree $0$ in $\Gamma(Q_+, V)$, and $M = \{x\} \neq C_V$ satisfies `Maximal (graphPlus V).IsClique {x}` with `({x} : Set E).ncard = 1`.

- **Amended statements (`Papers/arxiv_2605_21866/PlusMinusGraphs.lean`)**:
  - `ncard_maximal_isClique_graphPlus_of_ne`: for every maximal clique $M \neq C_V$ of $\Gamma(Q_+, V)$ in odd characteristic, $1 \le |M| \le 2$, with $|M| = 2$ if and only if $M$ contains an adjacent pair.
  - `ncard_maximal_isClique_graphPlus_eq_two_of_sqrt_lt_card`: when $\# V > q^{n/2}$, every affine coset $-x^2 + V$ contains a nonzero square by Lemma 2.4 (`exists_ne_zero_isSquare_translate_of_sqrt_lt_card`), so $\Gamma(Q_+, V)$ has no isolated vertices outside $C_V$ and every maximal clique $M \neq C_V$ has size $2$.

### 2. Proposition 3.1 and Theorem 1.3(ii) (`godard-reis.tex`, lines 129–131, 258–260): The $V = \{0\}$ Trivial-Subspace Edge Case

- **Note**:
  When $V = \{0\} = \bot$, we have $S_V = \{0\}$ and $N(0, \bot) = 1 = \#\bot$:
  1. If $q^n \equiv 3 \pmod{4}$ (for instance $q = 3$, $n = 3$, i.e., $\mathbb{F}_{27} / \mathbb{F}_3$), then $-1$ is not a square in $\mathbb{F}_{q^n}$, so $x^2 + y^2 = 0$ with $x \neq y$ has no solutions in $\mathbb{F}_{q^n}$; hence $\Gamma(Q_+, \{0\})$ is edgeless and $\omega(Q_+, \{0\}) = 1 \neq 2$, contradicting both Proposition 3.1 ($S_V = \{0\} \implies \omega(Q_+, V) = 2$) and Theorem 1.3(ii) ($N(0, V) = 1 \implies \omega(Q_+, V) = 2$) at $V = \{0\}$. Formalized in `cliqueNum_graphPlus_bot_counterexample_f27` (`Papers/arxiv_2605_21866/PlusMinusGraphs.lean`).
  2. If $n$ is odd and $q^n \equiv 1 \pmod{4}$ (for instance $q = 5$, $n = 3$, i.e., $\mathbb{F}_{125} / \mathbb{F}_5$, where $-1 = 2^2$), then $-1$ is a square in $\mathbb{F}_{q^n}$, so $\omega(Q_+, \{0\}) = 2 \neq 1 = \#\{0\}$, contradicting the odd-$n$ specialization $\omega(Q_+, V) = \# V$ of Theorem 1.3(ii) at $V = \{0\}$ (matching the paper's proof of Theorem 1.3(ii) at `godard-reis.tex:319`, which implicitly uses $N(0, V) = \# V > 1$). Formalized in `cliqueNum_graphPlus_bot_odd_counterexample_f125` (`Papers/arxiv_2605_21866/PlusMinusGraphs.lean`).

- **Amended statements (`Papers/arxiv_2605_21866/PlusMinusGraphs.lean` and `Papers/arxiv_2605_21866/MainResults.lean`)**:
  - `cliqueNum_graphPlus_of_squares_eq_zero`, `cliqueNum_graphPlus_eq`, `cliqueNum_graphPlus_eq_card_of_odd` (Proposition 3.1 / Theorem 1.3(ii) in `PlusMinusGraphs.lean`), and `thm_main` (Theorem 1.3 in `MainResults.lean`) include the non-triviality hypothesis `hV_bot : V ≠ ⊥` ($V \neq \{0\}$).
  - Unconditional variants `cliqueNum_graphPlus_of_squares_eq_zero_general`, `cliqueNum_graphPlus_eq_general` (`PlusMinusGraphs.lean`), and `thm_main_general` (`MainResults.lean`) hold for all subspaces including $V = \bot$ by evaluating the $N(0, V) = 1$ branch as `if IsSquare (-1 : E) then 2 else 1`.

### 3. Theorem 1.2 (`godard-reis.tex`, lines 105–107): Explicit Standing Hypothesis $n \ge 2$

- **Compiled source statement (`arXiv:2605.21866v1`, Section 1, Theorem 1.2, lines 105–107)**:
  > Let $q$ be an odd prime power and let $Q(X, Y) = a X^2 + b X Y + c Y^2 \in \mathbb{F}_{q^n}[X, Y]$ be a nonzero quadratic form. Then $\Gamma(Q, V)$ is undirected for every $\mathbb{F}_q$-vector subspace $V \subseteq \mathbb{F}_{q^n}$ if and only if $a = c$ or $b = 0$ and $a = -c \neq 0$.

- **Note**:
  Although the statement of Theorem 1.2 does not repeat $n \ge 2$, the paper states $n \ge 2$ as a standing assumption in the abstract (`godard-reis.tex`, line 83) and explicitly uses $q^{n-1} \ge 3 > 2$ in the proof (`godard-reis.tex`, line 305). For $n = 1$ ($E = F$), the characterization fails: `isUndirectedQuadDigraph_zmod_three_counterexample` (`Papers/arxiv_2605_21866/Defs.lean`) exhibits $Q(X, Y) = X^2 + X Y - Y^2 \neq 0$ over $F = E = \mathbb{F}_3$ ($\dim_{\mathbb{F}_3} \mathbb{F}_3 = 1$) with $a \neq c$ and $b \neq 0$, yet $\Gamma(Q, V)$ is undirected for every $\mathbb{F}_3$-subspace $V \subseteq \mathbb{F}_3$. Accordingly, `thm_first`, `isUndirectedQuadDigraph_forall_iff`, and `isUndirectedQuadDigraph_forall_iff_of_char_two` (`Papers/arxiv_2605_21866/Defs.lean`) include the standing hypothesis `hn : 2 ≤ Module.finrank F E`.

### 4. Section 1 Trivial Clique Bound (`godard-reis.tex`, lines 117–118): The $V = \{0\}$ Case for $\omega(Q_b, V) \le 2 \# V$

- **Compiled source statement (`arXiv:2605.21866v1`, Section 1, lines 117–118)**:
  > In particular, the degree of every vertex in $\Gamma(Q, V)$ is at most $2 \# V$, yielding the trivial bound $\omega(Q, V) \le 2 \# V$.

- **Note**:
  Bounding the maximum vertex degree by $2 \# V$ directly yields $\omega(Q, V) \le 2 \# V + 1$ (`cliqueNum_graphPlus_le_two_mul_card_add_one`, `cliqueNum_graphMinus_le_two_mul_card_add_one`, `cliqueNum_graphParam_le_two_mul_card_add_one` in `Papers/arxiv_2605_21866/Defs.lean`). For $Q_+$ (in odd characteristic) and $Q_-$, the sharper bound $\omega(Q, V) \le 2 \# V$ holds unconditionally for all subspaces including $V = \{0\}$ (`cliqueNum_graphPlus_le_two_mul_card`, `cliqueNum_graphMinus_le_two_mul_card`). For $Q_b$, however, $\omega(Q_b, V) \le 2 \# V$ fails at $V = \{0\}$ ($\# V = 1$) whenever $b = 1$ and $\mathbb{F}_{q^n}$ contains a primitive cube root of unity (i.e., $\mathrm{char}\,\mathbb{F}_{q^n} \neq 3$ and $3 \mid q^n - 1$). Over $F = \mathbb{F}_7$ and $E = \mathbb{F}_{49}$ (`GaloisField 7 2`), `cliqueNum_graphParam_bot_counterexample` (`Papers/arxiv_2605_21866/ParametricGraphs.lean`) shows that $\{1, 2, 4\} \subset \mathbb{F}_7 \subset E$ induces a triangle in $\Gamma(Q_1, \{0\})$, so $\omega(Q_1, \{0\}) = 3 > 2 = 2 \#\{0\}$. Thus `cliqueNum_graphParam_le_two_mul_card` and `cliqueNum_graphParam_le_two_mul_natCard` require `hV0 : V ≠ ⊥` ($V \neq \{0\}$), while `cliqueNum_graphParam_le_two_mul_card_add_one` holds unconditionally for all subspaces $V$.

## Source & Attribution

- **Title**: *Graphs from quadratic forms and vector spaces over finite fields*
- **Authors**: Jean Godard and Lucas Reis
- **Copyright**: Copyright © 2026 Jean Godard and Lucas Reis (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2605.21866v1](https://arxiv.org/abs/2605.21866v1) (formalized version: `arXiv:2605.21866v1`, 21 May 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original paper is provided under the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode) (provided "as-is", without warranties or representations of any kind).
- **Modifications / Adaptation Notice**: The Lean 4 source files under `Papers/arxiv_2605_21866/`, together with `README.md`, constitute an AI-generated formalization adapted from the `arXiv:2605.21866v1` preprint by translating its mathematical definitions, statements, and proofs into machine-checked Lean 4 code (including minor edge-case refinements noted in `## Formalization Notes`). No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and structural remarks of `arXiv:2605.21866v1` are formalized unconditionally in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms and zero conditional open-conjecture hypotheses.

Let $E / F$ be a finite extension of finite fields with $|F| = q$ and $[E : F] = n \ge 2$, modeled on `[Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]`, let $Q : E \times E \to E$ be a nonzero binary quadratic form (`QuadraticForm E (E × E)`), and let $V \subseteq E$ be an $F$-linear subspace (`Submodule F E`). The directed graph $\Gamma(Q, V)$ (`QuadraticSubspaceGraph.quadDigraph Q V`) on vertex set $E$ has an edge $x \to y$ whenever $x \neq y$ and $Q(x, y) \in V$.

Main formalized highlights include:

1. **Characterization of universally undirected forms (`thm_first`, `isUndirectedQuadDigraph_forall_iff`)**: for $n \ge 2$ and $Q(X, Y) = a X^2 + b X Y + c Y^2 \neq 0$, $\Gamma(Q, V)$ is undirected for every $F$-subspace $V \subseteq E$ if and only if $a = c$ or ($b = 0$ and $a = -c \neq 0$), reducing up to nonzero scalar scaling (`quadSimpleGraphIsoScale`, `exists_smul_canonical_quadForm`) to $Q_*(X, Y) = X Y$, $Q_+(X, Y) = X^2 + Y^2$, $Q_-(X, Y) = X^2 - Y^2$, and $Q_b(X, Y) = X^2 + b X Y + Y^2$ ($b \neq 0$).
2. **Character-sum foundations (`CharacterSums.lean`)**: odd-degree square-preimage counts (`sqPreimageCard_zero_eq_card_of_odd`), trace-dual subspace indicator sums (`traceDualSubmodule`, `sum_traceAddChar_traceDualSubmodule`), affine multiplicative character bounds via Gauss-sum Fourier inversion (`norm_sum_mulChar_translate_le`, `exists_ne_zero_isSquare_translate_of_sqrt_lt_card`), Cauchy–Schwarz bilinear bounds for $Q_b$ (`norm_sum_addChar_quadParam_le`), and the univariate Weil polynomial bound (`norm_sum_addChar_eval_le`) specialized from the Bombieri–Weil curve bound over `RatFunc F`.
3. **Structure of $\Gamma(Q_\pm, V)$ (`PlusMinusGraphs.lean`)**: maximal cliques, triangle-freeness when $S_V = \{0\}$, connected-component classification via $C_V$ and $A_y$, exact component count $q^n / \# V$ for $\Gamma(Q_-, V)$ when $\# V > q^{n/2}$, closed clique-number formulas in terms of $N(u, V)$, and the uniform deviation bound $|\omega(Q_\pm, V) - \# V| \le q^{n/2}$.
4. **Clique bounds, diameter $2$, and thresholds for $\Gamma(Q_b, V)$ (`ParametricGraphs.lean`, `MainResults.lean`)**: uniform upper bound $\omega(Q_b, V) \le q^{n/2} + 2$ (`cliqueNum_graphParam_le_sqrt_add_two`), sharpness up to $+2$ on half-degree intermediate fields $\mathbb{F}_{q^k} \subset \mathbb{F}_{q^{2k}}$ (`cliqueNum_graphParam_frobeniusPow_bounds`), diameter $2$ for $\# V \ge q^{3n/4}$ in odd characteristic (`thm_diam`), disconnectedness at dimension $n / 2$ via nonsquare-scaled subfields (`isolated_zero_and_not_connected_graphParam_scale_frobeniusPow`), and the exact degree-$4$ threshold $s(4) = 3$ (`connectivity_threshold_finrank_four`).
5. **Even characteristic (`Defs.lean`, `ParametricGraphs.lean`)**: characteristic-$2$ undirectedness (`a = c`), coset-clique decomposition of $\Gamma(Q_\pm, V)$ into $q^n / \# V$ cliques of size $\# V$ via $\tilde{V} = \{u \in E : u^2 \in V\}$ (`connectedComponentGraphPlusEquivQuotientOfCharTwo`, `cliqueNum_graphPlus_of_char_two`), and failure of the $q^{3n/4}$ diameter-$2$ theorem over $\mathbb{F}_{2^4} / \mathbb{F}_2$ (`exists_not_connected_graphParam_galoisField_two_four`).

## Module Map

| Paper section | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Defs, Theorem 1.2, degree & trivial clique bounds), Section 4.1, Section 5.1 ($Q_\pm$ in char $2$) | `Papers/arxiv_2605_21866/Defs.lean` | `quadDigraph`, `quadSimpleGraph`, `graphStar`, `graphPlus`, `graphMinus`, `graphParam`, `thm_first`, `isUndirectedQuadDigraph_forall_iff`, `cliqueNum_graphParam_le_two_mul_card`, `frobeniusPreimageSubmodule`, `cliqueNum_graphPlus_of_char_two` |
| Section 2 (Lemma 2.1, Remark 2.2, Lemmas 2.3–2.6) | `Papers/arxiv_2605_21866/CharacterSums.lean` | `sqPreimageCard`, `sqPreimageCard_zero_eq_card_of_odd`, `traceDualSubmodule`, `sum_traceAddChar_traceDualSubmodule`, `norm_sum_mulChar_translate_le`, `exists_ne_zero_isSquare_translate_of_sqrt_lt_card`, `norm_sum_addChar_quadParam_le`, `norm_sum_addChar_eval_le` |
| Section 3 (Proposition 3.1, Lemma 3.2, Remark 3.3), Section 4.2 `(i)`–`(iii)` & Eq. (1) | `Papers/arxiv_2605_21866/PlusMinusGraphs.lean` | `plusCoreClique`, `ncard_maximal_isClique_graphPlus_of_ne`, `prop_QPlus_isolated_maximal_clique_counterexample`, `cliqueNum_graphPlus_bot_counterexample_f27`, `cliqueNum_graphPlus_bot_odd_counterexample_f125`, `minusFiber`, `natCard_connectedComponent_graphMinus_eq_div_of_sqrt_lt_card`, `cliqueNum_graphPlus_eq`, `cliqueNum_graphMinus_eq_sup`, `abs_cliqueNum_graphPlus_sub_card_le_sqrt` |
| Section 1 & Section 4.2 `(iv)` (Theorem 1.3`(iv)`, Remark 1.4), Section 4.3 (Theorem 1.5, Remark 1.6), Section 5.1 ($Q_b$ in char $2$) | `Papers/arxiv_2605_21866/ParametricGraphs.lean` | `cliqueNum_graphParam_le_sqrt_add_two`, `cliqueNum_graphParam_frobeniusPow_bounds`, `thm_diam`, `isolated_zero_and_not_connected_graphParam_scale_frobeniusPow`, `nonvacuity_thm_diam_galoisField_three_four`, `exists_not_connected_graphParam_galoisField_two_four`, `cliqueNum_graphParam_bot_counterexample` |
| Unified Theorem 1.3, Section 5 ($s(4) = 3$), joint verification | `Papers/arxiv_2605_21866/MainResults.lean` | `thm_main`, `thm_main_general`, `connectivity_threshold_finrank_four`, `joint_nonvacuity_galoisField_three_four` |
