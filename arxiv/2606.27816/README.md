# On ideals in the semilattice of coarse equivalence classes of metrics (`arXiv:2606.27816v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladimir Manuilov's paper *On ideals in the semilattice of coarse equivalence classes of metrics* (`arXiv:2606.27816v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s. All paper-specific declarations live inside `namespace Papers.arxiv_2606_27816`.

## Formalization Notes

The notes below record statement and proof discrepancies found while formalizing the compiled text (lines 1–512, ending at `\end{document}`) of Vladimir Manuilov, *On ideals in the semilattice of coarse equivalence classes of metrics* (`corona-metrics.tex`, `arXiv:2606.27816v1`). Every item below is accompanied by a compiling Lean counterexample on genuine mathematical carriers and a sharp amended statement.

### 1. Proof of Lemma 3.4: meet vs. join witness (`corona-metrics.tex`, line 348, `arXiv:2606.27816v1`)

- **Note**: For a basic open neighborhood $U_{\alpha_1,\ldots,\alpha_n;\beta_1,\ldots,\beta_m}(F)$ of a nonempty ideal $F \in I(L)$ with $\alpha_i \in F$ and $\beta_j \notin F$, the proof sets $\gamma = \alpha_1 \land \cdots \land \alpha_n$ and concludes $F_\gamma \in U_{\alpha_1,\ldots,\alpha_n;\beta_1,\ldots,\beta_m}(F)$. While $\gamma \in F$ and $\beta_j \notin F_\gamma$ hold, $\alpha_i \in F_\gamma$ ($\alpha_i \preceq \gamma$) fails when $n \ge 2$ unless the $\alpha_i$ are comparable: whenever $a \npreceq b$ in a lattice $L$, $a \notin F_{a \land b}$.
- **Counterexample**:
  - `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.notMem_principal_inf_left`: for any `[Lattice L]` and $a, b \in L$ with $\neg (a \le b)$, $a \notin \mathrm{principal}(a \sqcap b)$.
  - `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.notMem_principal_inf_fin_two_prod`: in `Fin 2 × Fin 2`, `(1, 0) ∉ principal ((1, 0) ⊓ (0, 1))`.
- **Formalization**: Replacing the meet with the join $\gamma = \alpha_1 \lor \cdots \lor \alpha_n$ gives $\gamma \in F$ (since $F$ is a join-subsemilattice), $\alpha_i \le \gamma$ ($\alpha_i \in F_\gamma$) for all $i$, and $\beta_j \notin F_\gamma$ (by downward closure of $F$). This also removes the lattice hypothesis, yielding density of principal ideals in $I(L) \setminus \{\emptyset\}$ for every join-semilattice with a least element (`Papers.arxiv_2606_27816.Order.SemilatticeIdeal.subset_closure_range_principal`, `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal`).

### 2. Order direction for principal ideals (`corona-metrics.tex`, line 352, `arXiv:2606.27816v1`)

- **Note**: Line 352 states "If $a \preceq b$ then $F_b \subset F_a$". Since $F_a = \{c \in L : c \preceq a\}$, the relation $a \preceq b$ implies $F_a \subseteq F_b$, whereas $F_b \subseteq F_a$ fails whenever $a \prec b$.
- **Counterexample**:
  - `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.not_principal_subset_of_lt`: for any `[SemilatticeSup L]` and $a < b$, $\neg (\mathrm{principal}\,b \subseteq \mathrm{principal}\,a)$.
  - `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.not_principal_subset_fin_two`: in `Fin 2`, $\neg (\mathrm{principal}\,(1 : \mathrm{Fin}\,2) \subseteq \mathrm{principal}\,(0 : \mathrm{Fin}\,2))$.
- **Formalization**: `Papers.arxiv_2606_27816.Order.SemilatticeIdeal.principal_le_principal_iff` ($\mathrm{principal}\,a \le \mathrm{principal}\,b \iff a \le b$).

### 3. Theorem 4.2 (Part 1) and Lemma 4.3: $\Phi \circ \Psi = \mathrm{id}$ on $CS(X)$ (`corona-metrics.tex`, lines 110, 129, 392–407, `arXiv:2606.27816v1`)

- **Note**: Theorem 4.2 and Lemma 4.3 state $\Phi \circ \Psi = \mathrm{id}$ for all coarse structures $\mathcal{E} \in CS(X)$ (the abstract and introduction at lines 110 and 129 write $\Psi \circ \Phi = \mathrm{id}$ in prose), using the claim at line 369 that every countably generated coarse structure is induced by a real-valued metric. However, every metric coarse structure is coarsely connected (every pair $(x, y)$ forms a controlled singleton), whereas a general coarse structure need not be coarsely connected (for example, any proper equivalence relation on $X$), and on uncountable $X$ a coarsely connected coarse structure (such as the minimal connected coarse structure `CoarseSpace.minConnected X`) can fail to dominate any real-valued metric ($\Psi(\mathcal{E}) = \emptyset$). In both cases $\Phi(\Psi(\mathcal{E}))$ is the discrete coarse structure $\Delta_X$, not $\mathcal{E}$.
- **Counterexamples**:
  - `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_ne_fin_three`: on `Fin 3`, the pullback coarse structure `CoarseSpace.comap (fun x ↦ decide (x = 2)) ⊥` (partitioning `Fin 3` into `{0, 1}` and `{2}`) is non-discrete (`{(0, 1)}` is controlled) and disconnected (`{(0, 2)}` is not controlled), yet $\Phi(\Psi(c)) = \bot \neq c$.
  - `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_ne_nat`: on `ℕ`, the pullback coarse structure `CoarseSpace.comap (fun n ↦ decide (n = 0)) ⊥` (whose controlled sets are subsets of `{(0, 0)} ∪ (ℕ_{≥ 1} × ℕ_{≥ 1})`) is non-discrete (`{(1, 2)}` is controlled) and disconnected (`{(0, 1)}` is not controlled), yet $\Phi(\Psi(c)) = \bot \neq c$.
  - `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_minConnected_real`: on `ℝ`, `CoarseSpace.minConnected ℝ` is coarsely connected and strictly non-discrete, yet $\Psi(\mathrm{minConnected}\,\mathbb{R}) = \bot$ and $\Phi(\Psi(\mathrm{minConnected}\,\mathbb{R})) = \bot \neq \mathrm{minConnected}\,\mathbb{R}$.
- **Formalization**: `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff` proves $\Phi(\Psi(c)) = c \iff c = \bot \lor (\Psi(c) : \mathrm{Set}\,(M(X))).\mathrm{Nonempty}$. In particular, `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_of_countable` shows $\Phi(\Psi(c)) = c$ holds for every coarse structure $c$ on a countable set $X$ that is either discrete ($c = \bot$) or coarsely connected.

### 4. Theorem 4.2 (Part 2) and Lemma 4.4: $\Psi \circ \Phi \neq \mathrm{id}$ (`corona-metrics.tex`, lines 393, 411–424, `arXiv:2606.27816v1`)

- **Note**: Theorem 4.2 asserts $\Psi \circ \Phi \neq \mathrm{id}$ on $I(M(X))$ without a cardinality assumption on $X$, using a strictly increasing sequence $\delta_1 \prec \delta_2 \prec \cdots$ in $M(X)$. On a finite nontrivial set $X$, every metric is bounded so $M(X)$ is a singleton while $\Delta_X \neq X \times X$ in $CS(X)$, making $\Psi \circ \Phi = \mathrm{id}_{I(M(X))}$ on the two ideals $\emptyset$ and $M(X)$.
- **Counterexamples**:
  - `Papers.arxiv_2606_27816.CoarseSpace.idealOfCoarseSpace_coarseSpaceOfIdeal_eq_self_of_finite_nontrivial`: for every `[Finite X] [Nontrivial X]` and $F \in I(M(X))$, $\Psi(\Phi(F)) = F$.
  - `Papers.arxiv_2606_27816.CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_fin_two`: on `Fin 2`, `idealOfCoarseSpace ∘ coarseSpaceOfIdeal = id`.
- **Formalization**: `Papers.arxiv_2606_27816.CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite` proves $\Psi \circ \Phi \neq \mathrm{id}$ whenever $X$ is subsingleton (where $\Psi(\Phi(\emptyset)) = M(X) \neq \emptyset$) or infinite (via the strict chain construction of Lemma 4.4 in `Papers.arxiv_2606_27816.CoarseSpace.idealOfCoarseSpace_iSup_ne_iUnion_principal` and `Papers.arxiv_2606_27816.CoarseSpace.exists_ne_and_coarseSpaceOfIdeal_eq_of_infinite`).

### 5. Proposition 4.5: `[Nontrivial X]` hypothesis for the pointwise metric criterion (`corona-metrics.tex`, lines 428–436, `arXiv:2606.27816v1`)

- **Note**: Proposition 4.5 states that for any two ideals $F, G \in I(M(X))$, $\Phi(F) \subseteq \Phi(G)$ holds if and only if for every $\alpha \in F$, $a \in \alpha$, and $R > 0$, there exist $b \in \mathcal{M}(X)$ with $[b] \in G$ and $S > 0$ such that $a(x, y) < R \implies b(x, y) < S$ for all $x, y \in X$. The forward direction in the proof uses $\Phi(G) = \bigcup_{\beta \in G} \mathcal{E}_\beta$, which requires $G$ to be nonempty whenever $F$ is nonempty. When $|X| \le 1$ (`Subsingleton X`, e.g., $X = \mathrm{Unit}$), there is only one coarse structure on $X$ ($\Delta_X = X \times X$), so $\Phi(\top) = \Delta_X = \Phi(\bot)$ holds for $F = \top$ and $G = \bot$, whereas the right-hand metric condition fails because $G = \bot$ contains no metric classes.
- **Counterexample**:
  - `Papers.arxiv_2606_27816.CoarseSpace.not_coarseSpaceOfIdeal_le_iff_unit`: on `Unit`, taking `F = ⊤` and `G = ⊥` refutes the unrestricted equivalence.
- **Formalization**: `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_le_iff` proves the exact biconditional under `[Nontrivial X]` (where $|X| \ge 2$ ensures that $\Phi(F) \le \Phi(G)$ and $F$ nonempty force $G$ to be nonempty).

### 6. Proposition 5.2: $C^*_u(X, F) = C^*_u(X, \Phi(F))$ at the empty ideal (`corona-metrics.tex`, lines 136, 465–476, `arXiv:2606.27816v1`)

- **Note**: Proposition 5.2 states $C^*_u(X, F) = C^*_u(X, \Phi(F))$ for every ideal $F \in I(M(X))$, and its proof writes $\Phi(F) = \bigcup_{\alpha \in F} \mathcal{E}_\alpha$. When $F = \emptyset$ and $|X| \ge 2$, the join $\bigvee_{\alpha \in \emptyset} C^*_u(X, \alpha)$ in the lattice of unital $*$-subalgebras of $\mathbb{B}(\ell^2(X))$ is the scalar subalgebra $\mathbb{C} \cdot 1$, whereas $\Phi(\emptyset) = \Delta_X$ and $C^*_u(X, \Delta_X)$ is the algebra $\ell^\infty(X)$ of all bounded diagonal operators, which strictly contains $\mathbb{C} \cdot 1$.
- **Counterexample**:
  - `Papers.arxiv_2606_27816.CoarseSpace.idealUniformRoe_bot_ne_uniformRoe_coarseSpaceOfIdeal_bot`: for every `[Nontrivial X]`, `idealUniformRoe X ⊥ ≠ uniformRoe X (coarseSpaceOfIdeal ⊥)`.
- **Formalization**: `Papers.arxiv_2606_27816.CoarseSpace.idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal` proves `idealUniformRoe X F = uniformRoe X (coarseSpaceOfIdeal F)` for every **nonempty** ideal $F \in I(M(X))$, yielding `Papers.arxiv_2606_27816.CoarseSpace.idealUniformRoe_eq_of_coarseSpaceOfIdeal_eq` for nonempty ideals with equal $\Phi$.

### 7. Generalized Roe injectivity and non-metrizable Roe equality (`corona-metrics.tex`, lines 136 and 479, `arXiv:2606.27816v1`)

- **Note**:
  1. Section 1 (line 136) states that $C^*_u(X, F_1) = C^*_u(X, F_2)$ if and only if $\Phi(F_1) = \Phi(F_2)$.
  2. Section 5 (line 479) states that if $\mathcal{E}$ is not metrizable then $C^*_u(X, \mathcal{E})$ does not equal $C^*_u(X, d)$ for any metric $d \in \mathcal{M}(X)$.

  On $X = \mathbb{N}$, let $F^P$ (`properIdeal ℕ`) be the nonempty ideal of coarse equivalence classes of proper uniformly discrete metrics on $\mathbb{N}$. Every operator $T \in \mathbb{B}(\ell^2(\mathbb{N}))$ has square-summable rows and columns and can therefore be norm-approximated to arbitrary precision by operators supported in symmetric locally finite graphs $F \subseteq \mathbb{N} \times \mathbb{N}$ whose geodesic graph metric (completed off $F$ by $|2^i - 2^j|$) is proper. Hence $C^*_u(\mathbb{N}, F^P) = C^*_u(\mathbb{N}, \Phi(F^P)) = \mathbb{B}(\ell^2(\mathbb{N})) = C^*_u(\mathbb{N}, d_1)$, even though $\Phi(F^P) \subsetneq \mathcal{E}_{d_1}$ (the full set $\mathbb{N} \times \mathbb{N}$ is not controlled by any proper metric) and $\Phi(F^P)$ is not metrizable.
- **Counterexamples**:
  - `Papers.arxiv_2606_27816.CoarseSpace.coarseSpaceOfIdeal_properIdeal_ne_top_nat`: $\Phi(F^P) \neq \top$ on $\mathbb{N}$.
  - `Papers.arxiv_2606_27816.CoarseSpace.idealUniformRoe_properIdeal_nat_eq_top`: $C^*_u(\mathbb{N}, F^P) = \top = \mathbb{B}(\ell^2(\mathbb{N}))$.
  - `Papers.arxiv_2606_27816.CoarseSpace.not_exists_metric_toCoarseSpace_eq_coarseSpaceOfIdeal_properIdeal_nat`: $\Phi(F^P)$ is not induced by any uniformly discrete metric on $\mathbb{N}$.
  - `Papers.arxiv_2606_27816.CoarseSpace.exists_nonempty_ideals_idealUniformRoe_eq_and_coarseSpaceOfIdeal_ne`: `properIdeal ℕ` and `⊤` are nonempty ideals on $\mathbb{N}$ with `idealUniformRoe ℕ (properIdeal ℕ) = idealUniformRoe ℕ ⊤` and `coarseSpaceOfIdeal (properIdeal ℕ) ≠ coarseSpaceOfIdeal ⊤` (counterexample to the converse of line 136).
  - `Papers.arxiv_2606_27816.CoarseSpace.exists_not_metrizable_coarseSpace_uniformRoe_eq_metric`: `coarseSpaceOfIdeal (properIdeal ℕ)` is a non-metrizable coarse structure on $\mathbb{N}$ whose uniform Roe $C^*$-algebra equals `uniformRoe ℕ (discreteUnitMetric ℕ).toCoarseSpace` (counterexample to line 479).

## Source & Attribution

- **Title**: On ideals in the semilattice of coarse equivalence classes of metrics
- **Author**: Vladimir Manuilov (`V. Manuilov`)
- **Copyright**: Copyright © 2026 Vladimir Manuilov (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2606.27816v1](https://arxiv.org/abs/2606.27816v1) (`arXiv:2606.27816v1`, submitted `2026-06-26`, updated `2026-06-29`; LaTeX source `corona-metrics.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see Section 5 of CC BY 4.0 at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2606_27816/*.lean`) and the accompanying `README.md` are an AI-generated adaptation derived from the source preprint, translating and formalizing its mathematical definitions, statements, and proofs in Lean 4 (with sharp repairs and counterexamples documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

- **Axioms**: Verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Compiled TeX scope**: Formalizes all mathematical definitions, lemmas, propositions, theorems, and corollaries in the compiled body of `corona-metrics.tex` (lines 1–512, stopping at `\end{document}`). Uncompiled draft text appearing after `\end{document}` (lines 514–652) is excluded.
- **Adjusted formulations & counterexamples**: Several compiled statements fail in full generality (e.g., $\Phi \circ \Psi = \mathrm{id}$ for disconnected or uncountable coarse structures, $\Psi \circ \Phi \neq \mathrm{id}$ on finite nontrivial sets, Proposition 4.5 on subsingletons, $C^*_u(X, F) = C^*_u(X, \Phi(F))$ at the empty ideal $F = \emptyset$, the converse $C^*_u(X, F_1) = C^*_u(X, F_2) \implies \Phi(F_1) = \Phi(F_2)$, and non-metrizable Roe non-equality). Each discrepancy has a compiling counterexample and a sharp amended theorem documented in `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`corona-metrics.tex`) | Module | Summary of Formalized Content |
|:--- |:--- |:--- |
| Sections 1–2 (lines 107–281) | [`MetricLattice.lean`](Papers/arxiv_2606_27816/MetricLattice.lean) | Uniformly discrete metrics $\mathcal{M}(X)$, coarse equivalence classes $M(X)$, join $a \lor b$ and meet $\max(a,b) \sim a+b$, top element $\delta_1$, smallest element iff `Countable X` (`expTwoMetric`), strict chains, and non-distributivity for infinite $X$ |
| Section 3 (lines 283–355) | [`SemilatticeIdeals.lean`](Papers/arxiv_2606_27816/SemilatticeIdeals.lean) | Possibly-empty ideals `Order.SemilatticeIdeal L`, closed embedding into `{0, 1}^L`, compact Hausdorff topology, isolation of $\emptyset$, compactification `Order.NonemptySemilatticeIdeal L`, unique singleton ideal `principal ⊥`, and Lemma 3.4 / line 352 repairs |
| Section 5 foundations (line 463) | [`UniformRoeFoundation.lean`](Papers/arxiv_2606_27816/UniformRoeFoundation.lean) | $\ell^2(X)$ (`L2Space X`), orthonormal basis `deltaBasis`, matrix entries, `operatorSupport`, `algUniformRoe`, $C^*$-algebra `uniformRoe`, directed supremum union/closure theorem, and order-faithfulness on pseudometrics via `partialBijectionOp` |
| Section 4 (lines 357–437) | [`CoarseIdeals.lean`](Papers/arxiv_2606_27816/CoarseIdeals.lean) | Join-embedding `CoarseMetricClass X ↪o CoarseSpace X`, Galois connection $\Phi \dashv \Psi$, sharp criteria and counterexamples for $\Phi \circ \Psi = \mathrm{id}$ and $\Psi \circ \Phi \neq \mathrm{id}$, countable metric suprema, and Proposition 4.5 (`coarseSpaceOfIdeal_le_iff` + `Unit` counterexample) |
| Section 5 & line 136 (lines 136, 440–482) | [`UniformRoeIdeals.lean`](Papers/arxiv_2606_27816/UniformRoeIdeals.lean) | Generalized uniform Roe $C^*$-algebra `idealUniformRoe X F`, $C^*$-direct-limit universal property, least-upper-bound theorem (`isLUB_of_idealUniformRoe_eq`), nonempty Proposition 5.2 + empty-ideal counterexample, and `properIdeal ℕ` counterexamples to line 136 (converse) and line 479 |

## Key Formalized Results

All declarations below reside in `namespace Papers.arxiv_2606_27816`:

- **Lattice of metric coarse classes**: `CoarseSpace.UniformlyDiscreteMetric`, `CoarseSpace.CoarseMetricClass`, `CoarseSpace.instLatticeCoarseMetricClass`, `CoarseSpace.instOrderTopCoarseMetricClass`, `CoarseSpace.sup_eq_left_iff_exists_homeomorph`, `CoarseSpace.exists_isBot_coarseMetricClass_iff_countable`, `CoarseSpace.not_isDistrib_coarseMetricClass_of_infinite`.
- **Space of ideals**: `Order.SemilatticeIdeal`, `Order.SemilatticeIdeal.isClosedEmbedding_charFun`, `Order.SemilatticeIdeal.instCompactSpace`, `Order.SemilatticeIdeal.instT2Space`, `Order.SemilatticeIdeal.isOpen_singleton_bot`, `Order.SemilatticeIdeal.compactification_nonemptySemilatticeIdeal`, `Order.SemilatticeIdeal.isSingleton_iff_eq_principal_bot`.
- **Ideals and coarse structures**: `CoarseSpace.idealOfCoarseSpace` ($\Psi$), `CoarseSpace.coarseSpaceOfIdeal` ($\Phi$), `CoarseSpace.gc_coarseSpaceOfIdeal_idealOfCoarseSpace`, `CoarseSpace.coarseSpaceOfIdeal_idealOfCoarseSpace_eq_iff`, `CoarseSpace.idealOfCoarseSpace_comp_coarseSpaceOfIdeal_ne_id_of_subsingleton_or_infinite`, `CoarseSpace.coarseSpaceOfIdeal_le_iff`, `CoarseSpace.not_coarseSpaceOfIdeal_le_iff_unit`.
- **Generalized uniform Roe algebras**: `CoarseSpace.idealUniformRoe`, `CoarseSpace.existsUnique_starAlgHom_idealUniformRoe`, `CoarseSpace.isLUB_of_idealUniformRoe_eq`, `CoarseSpace.idealUniformRoe_eq_uniformRoe_coarseSpaceOfIdeal`, `CoarseSpace.idealUniformRoe_properIdeal_nat_eq_top`.
