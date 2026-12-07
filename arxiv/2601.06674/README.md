# Reduction and Classification of Higher-Order Markov Chains

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

* **Authors**: Christophe Gallesco, Caio Teodore Genovese Huss Oliveira, Daniel Yasumasa Takahashi
* **Source**: `arXiv:2601.06674v2` (`main.tex`; published version DOI `10.1016/j.spl.2026.110787`)
* **Umbrella module**: `Papers.arxiv_2601_06674` (`Papers/arxiv_2601_06674.lean`)

## Source & Attribution

- **Title**: *Reduction and classification of higher-order Markov chains*
- **Author(s)**: Christophe Gallesco, Caio Teodore Genovese Huss Oliveira, Daniel Yasumasa Takahashi
- **Copyright**: Copyright © 2026 Christophe Gallesco, Caio Teodore Genovese Huss Oliveira, Daniel Yasumasa Takahashi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06674 (`arXiv:2601.06674v2`); DOI: https://doi.org/10.1016/j.spl.2026.110787; arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

This directory provides a complete Lean 4 formalization of Sections 2–5 of `arXiv:2601.06674v2` in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
external megatheorem axioms, and zero open-conjecture assumptions. All core definitions and results
(Definitions 1–3, Theorem 1 unconditionally for all $m \ge 1$, Corollary 1, Propositions 1–4, the
Section 3 skeleton determination algorithm, the Section 4 tenth-order example, and the Section 5
complexity bounds and Remark 2 MTD analysis) are formalized faithfully. Three boundary-case and
remark edge cases in `arXiv:2601.06674v2` (Proposition 2 at $m = 1$, the post-Proposition-2
$K = 1$ remark on line 207, and the literal $\lambda_0 = 0$ distinct-kernel MTD remark on lines
414–421) are documented with compiling counterexamples, universal disproof theorems, and sharp
repaired criteria under `## Formalization Notes` below.

## Formalization Notes

### 1. Proposition 2 Strict-Positivity Clause at Memory Order $m = 1$

* **Compiled source location**: `arXiv:2601.06674v2`, `main.tex`,
  Section 2, Proposition 2, lines 189–192.
* **Mathematical note**: Proposition 2 states: *"Suppose that $X$ is irreducible. Then, the only two
  possible cases are $K = m$ or $K = 1$. In the case $K = 1$, we have $p(\mathbf{x}, a) > 0$ for
  all $\mathbf{x} \in A^m$ and $a \in A$."* The proof on lines 195–205 assumes $K < m$ and deduces
  $p(\mathbf{x}, a) > 0$ for all $\mathbf{x}, a$ and $K = 1$. When $m \ge 2$, the cases $K = m$ and
  $K = 1$ are disjoint, so $K = 1$ is equivalent to $K < m$ and Proposition 2 holds verbatim. At the
  boundary order $m = 1$ (permitted by the standing assumption $m \ge 1$ on line 75), the cases
  $K = 1$ and $K = m$ coincide, so an irreducible first-order Markov chain with zero diagonal entries
  satisfies $K = 1$ without satisfying $p(\mathbf{x}, a) > 0$ everywhere.
* **Lean counterexample and disproof**: `Papers.arxiv_2601_06674.twoCycleOrderOneKernel` in
  `Papers/arxiv_2601_06674/Classification.lean` defines the first-order ($m = 1$) deterministic
  $2$-cycle on $A = \mathrm{Fin}\,2$ ($0 \leftrightarrow 1$). The theorems
  `Papers.arxiv_2601_06674.isOrderMarkovKernel_twoCycleOrderOneKernel`,
  `Papers.arxiv_2601_06674.isIrreducible_reducedMatrix_twoCycleOrderOneKernel`,
  `Papers.arxiv_2601_06674.skeletonOrder_twoCycleOrderOneKernel`, and
  `Papers.arxiv_2601_06674.not_forall_pos_of_isIrreducible_of_skeletonOrder_eq_one` verify that it
  is irreducible with $K = 1$ yet $p((0), 0) = 0$.
* **Sharp repaired statements**:
  * `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible` (and its
    Markov-kernel twin
    `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel`) proves for
    all $m \ge 1$ that irreducibility implies $(K = m \lor K = 1)$ and $(K < m \to \forall x, a,\;
    0 < p(x, a))$, matching the proof on lines 195–205.
  * `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le` (and
    `Papers.arxiv_2601_06674.skeletonOrder_eq_order_or_eq_one_of_isIrreducible_kernel_of_two_le`)
    proves the literal implication $K = 1 \to \forall x, a,\; 0 < p(x, a)$ for all $m \ge 2$.

### 2. Post-Proposition-2 Remark on $K = 1$ and Irreducibility

* **Compiled source location**: `arXiv:2601.06674v2`, `main.tex`,
  Section 2, line 207 (`"When K = 1, the chain is clearly irreducible."`).
* **Mathematical note**: Under Definition 1 (`main.tex` lines 89–98), $K = 1 + \sup_{\mathbf{x}}
  \tau_{\mathbf{x}} = 1$ holds whenever $\tau(\mathbf{x}, a) = 0$ for all $(\mathbf{x}, a)$, i.e.,
  whenever the zero/positivity of $p(\mathbf{x}, a)$ depends only on the most recent symbol $x_m$.
  This includes arbitrary reducible first-order-support chains (for instance, chains with two
  absorbing symbols or globally prohibited symbols), even when $m \ge 2$.
* **Lean counterexample and disproof**:
  `Papers.arxiv_2601_06674.reducibleOrderOneSkeletonKernel` in
  `Papers/arxiv_2601_06674/Classification.lean` defines the second-order ($m = 2$) binary kernel
  $p((x_0, x_1), a) = \mathbf{1}\{a = x_1\}$ on $A = \mathrm{Fin}\,2$. The theorems
  `Papers.arxiv_2601_06674.isOrderMarkovKernel_reducibleOrderOneSkeletonKernel`,
  `Papers.arxiv_2601_06674.skeletonOrder_reducibleOrderOneSkeletonKernel`,
  `Papers.arxiv_2601_06674.not_isIrreducible_reducedMatrix_reducibleOrderOneSkeletonKernel`, and
  `Papers.arxiv_2601_06674.not_forall_isIrreducible_of_skeletonOrder_eq_one` establish that
  $K = 1$ holds while $\mathbb{P}$ is reducible (even for $m \ge 2$).
* **Sharp repaired statement**:
  `Papers.arxiv_2601_06674.isIrreducible_reducedMatrix_of_forall_pos` proves that $\mathbb{P}$ is
  irreducible whenever $p(\mathbf{x}, a) > 0$ for all $\mathbf{x} \in A^m$ and $a \in A$.

### 3. Remark 2 Essential-Irreducibility Criterion for MTD Models ($\lambda_0 = 0$)

* **Compiled source location**: `arXiv:2601.06674v2`, `main.tex`,
  Section 5, Remark 2, lines 414–421.
* **Mathematical note**: Remark 2 considers Mixture Transition Distribution (MTD) kernels
  $p(\mathbf{x}, a) = \lambda_0 p_0(a) + \sum_{i=1}^m \lambda_i p_i(x_{m+1-i}, a)$ and states that
  when $\lambda_0 = 0$, if $\tilde{P}(a, b) = \sum_{i=1}^m \lambda_i p_i(a, b)$ is irreducible and
  aperiodic, then $X$ is essentially irreducible (citing De Santis & Piccioni 2015). When the lag
  kernels $p_i$ are allowed to differ across lags $i$ and $\lambda_1 = 0$, decoupled parity blocks
  can support multiple disjoint closed communicating classes even when $\tilde{P}$ is irreducible
  and aperiodic.
* **Lean counterexample and disproof**: `Papers.arxiv_2601_06674.mtdCounterexampleKernel` in
  `Papers/arxiv_2601_06674/MTD.lean` takes $m = 4$, $A = \mathrm{Fin}\,3$, $\lambda_0 = \lambda_1 =
  \lambda_3 = 0$, $\lambda_2 = \lambda_4 = 1/2$, $p_2(a, b) = \mathbf{1}\{b = a + 1\}$, and
  $p_4(a, b) = \mathbf{1}\{b = a + 2\}$. Then $\tilde{P}(a, b) = \frac{1}{2}\mathbf{1}\{a \ne b\}$
  is irreducible and aperiodic
  (`Papers.arxiv_2601_06674.isIrreducible_mtdMixtureMatrix_counterexample`,
  `Papers.arxiv_2601_06674.boolStatePeriod_mtdMixtureMatrix_counterexample`), yet $\mathbb{P}$ has
  two disjoint closed sets of sizes $6$ and $3$ (`![0,0,1,1] → …` and `![0,2,1,0] → …`), so the
  chain is not essentially irreducible
  (`Papers.arxiv_2601_06674.not_isEssentiallyIrreducibleOrder_mtdCounterexampleKernel`,
  `Papers.arxiv_2601_06674.not_forall_isEssentiallyIrreducibleOrder_mtdKernel`).
* **Sharp repaired criteria**:
  * `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_lag_one_pos`: when
    $\lambda_0 = 0$ and $\lambda_1 > 0$, irreducibility of $\tilde{P}$ alone (even without
    aperiodicity) implies essential irreducibility of $X$.
  * `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_const_kernel`: when
    $\lambda_0 = 0$ and all lag kernels coincide with a single kernel $p_i = P$ (the imitation
    model of De Santis & Piccioni 2015), irreducibility and aperiodicity of $P$ imply essential
    irreducibility of $X$.
  * `Papers.arxiv_2601_06674.isEssentiallyIrreducibleOrder_mtdKernel_of_noise_pos`: when
    $\lambda_0 > 0$, the MTD chain is automatically essentially irreducible.

## Mathematical Overview

Given a finite nonempty alphabet $A$ and an $m$-th order Markov transition kernel
$p : A^m \times A \to [0, 1]$ ($m \ge 1$), the classical reduction embeds the process as a
first-order Markov chain on $A^m$ with sparse row-stochastic transition matrix $\mathbb{P}$ and
Markov kernel `Papers.arxiv_2601_06674.reducedKernel`. Rather than classifying $\mathbb{P}$
directly on $|A|^m$ states, the paper associates to $p$:

1. The **skeleton** $\mathcal{S} = \bigcup_{\mathbf{x} \in A^m} \{\mathbf{x}_{m - \tau_{\mathbf{x}}}^m\}$
   (`Papers.arxiv_2601_06674.skeleton`) of minimal nonempty suffix contexts determining whether
   each one-step transition is prohibited ($p = 0$) or permitted ($p > 0$), of maximal length
   $K = 1 + \sup_{\mathbf{x} \in A^m} \tau_{\mathbf{x}} \in \{1, \dots, m\}$
   (`Papers.arxiv_2601_06674.skeletonOrder`).
2. The **Boolean skeleton matrix** $\mathbb{M} \in \mathbb{B}^{A^K \times A^K}$
   (`Papers.arxiv_2601_06674.skeletonMatrix`) over `BoolSemifield`, whose closed communicating
   classes $\mathcal{C}_1, \dots, \mathcal{C}_N$ and periods classify the recurrent classes
   $\mathcal{R}_1, \dots, \mathcal{R}_N$ and periods of $\mathbb{P}$ and `reducedKernel`
   unconditionally via the admissible word set $\mathcal{A} \subseteq A^m$
   (`Papers.arxiv_2601_06674.admissibleWords`).
3. A **bottom-up context-tree pruning algorithm**
   (`Papers.arxiv_2601_06674.skeletonDeterminationTree`) on the full $|A|$-ary context tree of
   depth $m$ (`Papers.arxiv_2601_06674.fullContextTree`) that iteratively removes sister leaves
   of depth-$\ge 1$ parent nodes sharing identical binary transition vectors, halting with a reduced
   suffix tree isomorphic to $\mathcal{S}$ whose leaf transition vectors recover $\mathbb{M}$.
4. **Structural criteria** for essential irreducibility (existence of a unique recurrent class, and
   consequently a unique stationary probability measure on $A^m$) and irreducibility, illustrated on
   a genuine $10$-th order binary Markov chain ($|A|^{10} = 1024$) whose skeleton has order $K = 3$
   ($|A|^3 = 8$), together with computational-cost comparisons and MTD criteria.

## Section-to-Module Mapping

| Paper Section (`arXiv:2601.06674v2`) | Lean Module | Key Declarations (`Papers.arxiv_2601_06674.*`) |
| :--- | :--- | :--- |
| Section 2 (lines 104–107, 143–147, 154, 175–182; Section 5 lines 402–405): Boolean matrix algebra, communicating/closed classes, periods, state-space partition, and stochastic/Markov-kernel bridges | `Papers/arxiv_2601_06674/BooleanMatrix.lean` | `instBooleanAlgebraBoolSemifield`, `matrix_booleanAlgebra_sup_eq_add`, `BoolReaches`, `boolCommunicatingClass`, `IsBoolClosedClass`, `bool_partition_closedClasses`, `boolClassPeriod`, `existsUnique_isBoolClosedClass_iff_exists_col_ones`, `boolSupport`, `rowStochasticToKernel_isRecurrent_iff`, `rowStochasticToKernel_period_eq`, `existsUnique_invariant_probabilityMeasure_of_existsUnique_closedClass` |
| Section 2 (lines 73–81, 89–98, 108–123): Word combinatorics, $m$-th order kernels, reduced matrix $\mathbb{P}$ & $m$-step / full-past path-law conditional formulas, Definition 1 ($\tau(x,a)$, $\tau_x$, $\mathcal{S}$, $K = 1 + \sup_x \tau_x$), Definition 2 ($\mathbb{M}$, $\mathcal{A}$), and path lifting/projection | `Papers/arxiv_2601_06674/Skeleton.lean` | `IsOrderMarkovKernel`, `reducedMatrix`, `reducedKernel`, `orderMarkovCoord_cond_eq`, `orderMarkovCoord_cond_fullPast_eq`, `contextOrder`, `maxContextOrder`, `skeleton`, `skeletonOrder`, `one_le_skeletonOrder`, `skeletonMatrix`, `admissibleWords`, `reducedMatrix_pos_iff_skeletonMatrix_eq_one`, `reducedMatrix_pow_pos_of_skeletonMatrix_pow_eq_one` |
| Section 2 (line 134): Transient-state separation witnesses between $\mathbb{M}$ and $\mathbb{P}$ | `Papers/arxiv_2601_06674/TransientWitnesses.lean` | `exists_skeletonTransient_empty_and_reducedTransient_nonempty`, `exists_skeletonTransient_single_class_and_multiple_reducedTransient_classes` |
| Section 2 (lines 125–215) & Section 5 (lines 402–405): Unconditional Theorem 1, Definition 3, Corollary 1, Propositions 1–4, and Proposition 2 ($m = 1$) / line 207 ($K = 1$) boundary witnesses | `Papers/arxiv_2601_06674/Classification.lean` | `liftedSkeletonClass`, `recurrentClasses_of_skeletonClosedClasses`, `isRecurrentOrderClass_liftedSkeletonClass`, `IsEssentiallyIrreducibleOrder`, `IsEssentiallyIrreducibleOrder.existsUnique_invariant_probabilityMeasure`, `isEssentiallyIrreducibleOrder_of_existsUnique_skeletonClosedClass`, `existsUnique_skeletonClosedClass_iff_exists_col_ones`, `skeletonOrder_eq_order_or_eq_one_of_isIrreducible`, `skeletonOrder_eq_order_or_eq_one_of_isIrreducible_of_two_le`, `not_isIrreducible_reducedMatrix_of_one_lt_of_lt`, `isIrreducible_reducedMatrix_of_forall_pos`, `twoCycleOrderOneKernel`, `not_forall_pos_of_isIrreducible_of_skeletonOrder_eq_one`, `reducibleOrderOneSkeletonKernel`, `not_forall_isIrreducible_of_skeletonOrder_eq_one`, `not_isIrreducible_reducedMatrix_of_mem_skeleton_lt`, `isEssentiallyIrreducibleOrder_iff_exists_col_pos` |
| Section 3 (lines 228–326) & Section 5 (lines 408–412): Context trees, conditional node probabilities $q$, transition vectors, skeleton determination algorithm, leaf-matrix recovery, pruning witness, and operation bounds | `Papers/arxiv_2601_06674/Algorithm.lean` | `fullContextTree`, `IsFullSuffixTree`, `reconstructSuffixTree_treeLeaves`, `nodeCondProb`, `nodeTransitionVec`, `sampleTransitionVec_eq_nodeTransitionVec`, `pruneDepthStep`, `pruneDepthStep_one`, `pruneDepthStep_sampleTransitionVec_eq`, `skeletonDeterminationTree`, `coe_treeLeaves_skeletonDeterminationTree_eq_skeleton`, `skeletonMatrix_eq_sum_leaf_nodeTransitionVec`, `pruneDepthStep_pruningExampleKernel_spec`, `skeleton_naive_power_ops_le_reduced_card`, `card_fullContextTree_lt_two_mul_pow` |
| Section 4 (lines 328–395): $10$-th order binary Markov chain example ($m = 10$, $K = 3$) | `Papers/arxiv_2601_06674/Application.lean` | `IsOrderTenExampleSpec`, `orderTenExampleKernel`, `orderTenExampleKernel_depends_on_oldest_coord`, `nodeCondProb_of_isOrderTenExampleSpec`, `skeleton_of_isOrderTenExampleSpec`, `skeletonOrder_of_isOrderTenExampleSpec`, `skeletonMatrix_eq_one_iff_of_isOrderTenExampleSpec`, `skeletonMatrix_table_of_isOrderTenExampleSpec`, `boolClosedClasses_reducedMatrix_of_isOrderTenExampleSpec`, `IsEssentiallyIrreducibleOrder.of_isOrderTenExampleSpec`, `existsUnique_invariant_probabilityMeasure_of_isOrderTenExampleSpec`, `not_isIrreducible_reducedMatrix_of_isOrderTenExampleSpec`, `reducedMatrix_row_support_card_le_two`, `orderTenExampleKernel_summary` |
| Section 5 (lines 414–421, Remark 2): Mixture Transition Distribution (MTD) models, $\lambda_0 = 0$ counterexample & disproof, and sharp essential-irreducibility criteria | `Papers/arxiv_2601_06674/MTD.lean` | `mtdKernel`, `mtdMixtureMatrix`, `isOrderMarkovKernel_mtdKernel`, `mtdMixtureMatrix_mem_rowStochastic`, `mtdCounterexampleKernel`, `isIrreducible_mtdMixtureMatrix_counterexample`, `boolStatePeriod_mtdMixtureMatrix_counterexample`, `not_isEssentiallyIrreducibleOrder_mtdCounterexampleKernel`, `not_forall_isEssentiallyIrreducibleOrder_mtdKernel`, `isEssentiallyIrreducibleOrder_mtdKernel_of_lag_one_pos`, `isEssentiallyIrreducibleOrder_mtdKernel_of_const_kernel`, `isEssentiallyIrreducibleOrder_mtdKernel_of_noise_pos` |
