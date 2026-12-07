# Decidability of MSO Reparameterization over Countable Chains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Alexander Rabinovich, *"Decidability of MSO Reparameterization over Countable Chains"* (`arXiv:2605.18248v1`).

## Source & Attribution

- **Title**: *Decidability of MSO Reparameterization over Countable Chains*
- **Author(s)**: Alexander Rabinovich
- **Copyright**: Copyright © 2026 Alexander Rabinovich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.18248v1 (`arXiv:2605.18248v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every compiled definition, remark, lemma, proposition, and theorem in Sections 1–5 of `arXiv:2605.18248v1` is formalized under `namespace Papers.arxiv_2605_18248` and re-exported by `Papers/arxiv_2605_18248.lean`. Six boundary/indexing conditions where the literal LaTeX statements in `arXiv:2605.18248v1` admit counterexamples are documented in `## Formalization Notes` below, each accompanied by a compiling public counterexample theorem and the corresponding sharp repaired theorem and downstream proofs.

## Module Structure

| Module | Contents |
|---|---|
| `Papers/arxiv_2605_18248/Defs.lean` | Labelled chains, countable chains, MSO syntax/semantics, definability (Def. 2.1), bounded-preimage, functional, and coordinate reparameterizations (Def. 1.1) |
| `Papers/arxiv_2605_18248/Types.lean` | Computable atomic and rank-$r$ MSO types, Hintikka formulas and partitions (Lem. 2.2), chain-sum type compositionality (Prop. 2.3) |
| `Papers/arxiv_2605_18248/LocalNormalForm.lean` | Interval decomposition, `orderedTypeFormula` (Eq. (1)), and local normal form for ordered tuples (Lem. 2.4) |
| `Papers/arxiv_2605_18248/Interpretations.lean` | Relational MSO syntax, many-dimensional point MSO interpretations (Def. 3.1, Rem. 3.2), lowering interpretation dimension via reparameterization (Prop. 3.3), bridge from labelled chains to relational structures |
| `Papers/arxiv_2605_18248/CantorShuffle.lean` | Cantor's back-and-forth theorem for densely colored countable linear orders and dense shuffle chains |
| `Papers/arxiv_2605_18248/SigmaSum.lean` | Generalized sum type congruence, associativity of type addition, finite-power type operations, and idempotent finite powers |
| `Papers/arxiv_2605_18248/TypeOps.lean` | Finite least fixed points, effective $\omega$, $\omega^*$, and shuffle type operators, and finite/infinite Ramsey helpers |
| `Papers/arxiv_2605_18248/OmegaExact.lean` | Exactness of the effective $\omega$-sum type operator |
| `Papers/arxiv_2605_18248/OmegaStarExact.lean` | Exactness of the effective $\omega^*$-sum type operator and first-order shuffle step |
| `Papers/arxiv_2605_18248/ShuffleSound.lean` | Soundness of the second-order dense-shuffle step |
| `Papers/arxiv_2605_18248/ShuffleExact.lean` | Completeness of the dense-shuffle operator and exact compositionality for $\omega$, $\omega^*$, and shuffle chains |
| `Papers/arxiv_2605_18248/CountableSat.lean` | Computable set `countableTypes` of MSO sentence types realized by countable $k$-chains (via Shelah's decomposition / Rabin's theorem) and decidability of countable chain satisfiability |
| `Papers/arxiv_2605_18248/Pumpability.lean` | Finite triangle Ramsey theorem, minimum preservation, computable pumpability (`IsPumpablePair`), Lemma 4.2 (`lem_pump_eq`), Lemma 4.4 / Remark 4.5 (`decrease_dimension`), and counterexamples to the literal statements of Lemmas 4.2 and 4.4 |
| `Papers/arxiv_2605_18248/NoDecrement.lean` | Generalized finite-sum congruence with first-order parameters, block chains, Lemma 4.6 (`lem_no_decrement`, all 3 parts), and a counterexample to the literal statement of Lemma 4.6 |
| `Papers/arxiv_2605_18248/ReparamOps.lean` | Projection image formula, minimal reparameterization (Def. 4.7), Proposition 4.8 (`prop_same_min`), coordinate padding, Lemma 4.9 (`lem_disj_max`), and counterexamples to the literal statements of Lemma 4.9 and Theorem 4.1 at arity $n = 0$ |
| `Papers/arxiv_2605_18248/Reparameterization.lean` | Effective computation of minimal functional coordinate reparameterizations (Prop. 4.10, Rem. 4.11) and decidability of $m$-dimensional reparameterizations (Theorem 4.1 / `thm_m_dim_reparam`) |
| `Papers/arxiv_2605_18248/GrowthRate.lean` | Tuple sets, chain and class growth functions, asymptotic $\Theta$ equivalence, buffer-expansion lower bound, Theorem 5.1 (`th_growth`), and a counterexample to the literal statement of Theorem 5.1 for unsatisfiable formulas |
| `Papers/arxiv_2605_18248.lean` | Root export module and non-degenerate joint-hypothesis non-vacuity witnesses |

## Theorem Map

| Source item (`arXiv:2605.18248v1`) | Lean 4 declaration (`namespace Papers.arxiv_2605_18248`) |
|---|---|
| Def. 1.1 (Reparameterization) | `IsBoundedPreimageReparam`, `IsReparameterization`, `IsCoordReparameterization` |
| Def. 2.1 (Definability) | `definedRelation`, `MSODefinable`, `chainClassOf`, `MSODefinableClass` |
| Lem. 2.2 (Hintikka) | `hintikka_partition_valid`, `hintikka_partition_disjoint`, `hintikka_equiv_decomp` |
| Prop. 2.3 (Sum of types) | `chainType_sum`, `chainSentType_sum` |
| Lem. 2.4 (Local normal form) | `localNormalForm`, `realize_localNormalForm`, `realize_localNormalForm_iff_exists` |
| Def. 3.1 (MSO interpretation) | `MSOInterpretation`, `MSOInterpretation.Model`, `MSOInterpretation.IsDim`, `MSOInterpretation.EquivOn` |
| Rem. 3.2 (Injective and congruence interpretations) | `CongruenceMSOInterpretation`, `CongruenceMSOInterpretation.QuotientModel`, `CongruenceMSOInterpretation.quotientEquiv` |
| Prop. 3.3 (Dimension reduction for interpretations) | `interpretation_reparameterization` (with chain bridge `definesLinearOrderOn_chains`, `isRelReparameterization_of_isReparameterization`) |
| Thm. 4.1 (Decidability of $m$-dimensional reparameterizations) | `decideBoundedPreimageReparam`, `constructMReparam`, `thm_m_dim_reparam` |
| Lem. 4.2 (Pumping equivalence) | `pumpRank`, `pumpBound`, `lem_pump_eq` |
| Def. 4.3 (Pumpable pair of types) | `IsPumpablePair`, `isPumpablePairB`, `isPumpablePairB_iff` |
| Eq. (1) (Ordered interval-type formula) | `orderedTypeFormula` |
| Lem. 4.4 & Rem. 4.5 (Eliminating a non-pumpable variable) | `elimCoordFormula`, `decrease_dimension` |
| Lem. 4.6 (Non-decrement when all adjacent pairs are pumpable) | `lem_no_decrement` |
| Def. 4.7 (Minimal reparameterization) | `IsMinimalReparameterization`, `minReparamDim` |
| Prop. 4.8 (Preservation of reparameterization dimension) | `reparamToProj`, `reparamFromProj`, `prop_same_min` |
| Lem. 4.9 (Disjunction of reparameterizable formulas) | `disjMaxDim`, `disjReparamFormula`, `lem_disj_max` |
| Prop. 4.10 & Rem. 4.11 (Computability of a minimal reparameterization) | `computeMinimalReparam`, `computeMinimalReparam_spec` |
| Thm. 5.1 (Polynomial growth rate) | `tupleSet`, `chainGrowth`, `classGrowth`, `IsTheta`, `computeGrowthDegree`, `th_growth` |

## Formalization Notes

During formalization of `arXiv:2605.18248v1`, six boundary or indexing conditions were found to be necessary for literal validity of the stated lemmas and theorems. In each case we formalize a counterexample theorem to the literal statement under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) together with the sharp repaired statement and all downstream consequences:

1. **Lemma 4.2 and Definition 4.3 (Pumpable pair of types) (`arXiv:2605.18248v1`):**
   The literal wording omits the explicit requirement that $\tau_2$ have a minimum element (and that $\tau$ be nonempty countable). Without the minimum condition on $\tau_2$, taking $\varphi(x) := \bot$ and $\tau = \tau_1 = \tau_2 = \mathrm{type}^q(\mathbb{Q})$ (with $q = \mathrm{qr}(\varphi) + 2$) yields a nonempty countable idempotent type satisfying $\tau_1 + \tau = \tau_1$, $\tau + \tau_2 = \tau_2$, and vacuously $\mathrm{type}^q((-\infty, x)) = \tau_1 \wedge \mathrm{type}^q([x, \infty)) = \tau_2 \to \varphi(x)$ (since $[x, \infty)$ has a minimum whereas $\mathbb{Q}$ does not), even though $\varphi$ has no realizations.
   - Counterexample: `Papers.arxiv_2605_18248.lem_pump_eq_literal_counterexample` (`Pumpability.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.lem_pump_eq` (`Pumpability.lean`), requiring countable $\tau_1$, minimum-having countable $\tau_2$, and a pumpable pair (`IsPumpablePair`, with nonempty countable idempotent $\tau$).

2. **Lemma 4.4 (`arXiv:2605.18248v1`):**
   In the literal definition of $G_i(x_1, \dots, x_k, y_1, \dots, y_{k-1})$, the upper conjunction writes $\bigwedge_{j > i} y_j = x_{j-1}$ over $j \in \{1, \dots, k-1\}$ instead of $y_j = x_{j+1}$ for $j \ge i$. For $k = 2$ variables, $i = 1$ (1-indexed), and $(\tau_0, \tau_1, \tau_2) = (\mathrm{type}^2(\emptyset), \mathrm{type}^2(\{0\}), \mathrm{type}^2(\{0\}))$, both adjacent pairs $(\tau_0, \tau_1)$ and $(\tau_1, \tau_2)$ are non-pumpable, yet both conjunctions $\bigwedge_{j < 1} y_j = x_j$ and $\bigwedge_{j > 1} y_j = x_{j-1}$ over $j \in \{1\}$ are empty, leaving $y_1$ unconstrained and violating functionality on the $2$-element chain.
   - Counterexample: `Papers.arxiv_2605_18248.lem_decrease_dimension_literal_counterexample` (`Pumpability.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.decrease_dimension` (`Pumpability.lean`), using `elimCoordFormula` (`y_j = x_j` for $j < i$ and `y_j = x_{j+1}` for $j \ge i$).

3. **Lemma 4.6 (`arXiv:2605.18248v1`):**
   The literal statement omits the explicit hypotheses that $q \ge 2$, that $\tau_0$ is realized by a countable chain, and that each $\tau_1, \dots, \tau_m$ is realized by a countable chain with a minimum element. For $k = 0$, $m = 1$, $q = 2$, and $\tau_0 = \tau_1 = \mathrm{type}^2(\mathbb{Q})$, the adjacent pair $(\tau_0, \tau_1)$ is pumpable (witnessed by $\mathbb{Q} + \mathbb{Q} \cong \mathbb{Q}$), yet `orderedTypeFormula τ` is unsatisfiable over all chains (since $[a_0, \infty)$ has a minimum whereas $\mathbb{Q}$ does not), so all three conclusions of Lemma 4.6 fail simultaneously and `orderedTypeFormula τ` admits a $0$-dimensional reparameterization.
   - Counterexample: `Papers.arxiv_2605_18248.lem_no_decrement_literal_counterexample` (`NoDecrement.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.lem_no_decrement` (`NoDecrement.lean`), establishing all three parts under $q \ge 2$, $\tau_0 \in \mathrm{countableTypes}$, and $\tau_{i+1} \in \mathrm{hasMinCountableTypes}$.

4. **Lemma 4.9 (`arXiv:2605.18248v1`) at arity $n = 0$:**
   For positive arity $n \ge 1$, the coordinate-padding proof pads each $d_j$-dimensional reparameterization up to $d = \max(d_1, d_2)$ by repeating a domain coordinate $x_0$. When $n = 0$ (sentences, no free first-order variables), no domain variable exists to pad with. Over the MSO-definable class $\mathcal{C} = \mathrm{chainClassOf}(\mathrm{isNonemptySentence})$ of nonempty countable $0$-chains, $\psi_1 = \top$ has a $0$-dimensional functional reparameterization and $\psi_2 = \mathrm{hasMinSentence}$ has a $1$-dimensional functional reparameterization ($y_0 = \min M$), so $\max(d_1, d_2) = 1$, yet $\psi_1 \vee \psi_2 \equiv \top$ has no $1$-dimensional functional reparameterization over $\mathcal{C}$ because any functional $1$-dimensional formula over $(\mathbb{Q}, <)$ would define a single point invariant under the order automorphism $q \mapsto q + 1$.
   - Counterexample: `Papers.arxiv_2605_18248.lem_disj_max_literal_counterexample` (`ReparamOps.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.lem_disj_max` (`ReparamOps.lean`), stated and proved for all positive arities $n = n' + 1 \ge 1$.

5. **Theorem 4.1 (`arXiv:2605.18248v1`) at arity $n = 0$, $m \ge 1$:**
   By the same automorphism obstruction on $(\mathbb{Q}, <)$, for arity $n = 0$ and any target dimension $m \ge 1$, the sentence $\varphi = \top$ over $\mathcal{C} = \mathrm{chainClassOf}(\mathrm{isNonemptySentence})$ admits an $m$-dimensional bounded-preimage reparameterization ($G(y_1, \dots, y_m) := \top$, since the domain $\mathrm{Fin}\,0 \to M$ has cardinality $1$), yet admits no exact $m$-dimensional *functional* reparameterization (while its minimal functional reparameterization has dimension $0 \le m$). For all positive arities $n \ge 1$, exact $m$-dimensional functional coordinate reparameterizations exist whenever an $m$-dimensional bounded-preimage reparameterization exists.
   - Counterexample: `Papers.arxiv_2605_18248.thm_m_dim_reparam_zero_arity_counterexample` (`ReparamOps.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.thm_m_dim_reparam` (`Reparameterization.lean`), establishing (1) decidability of $m$-dimensional bounded-preimage reparameterization for all $n, m \ge 0$, (2) effective construction of an exact $m$-dimensional functional coordinate reparameterization for all $n \ge 1$, and (3) effective construction of a minimal functional coordinate reparameterization of dimension $d \le m$ for all $n \ge 0$.

6. **Theorem 5.1 (`arXiv:2605.18248v1`) for unsatisfiable $\varphi$:**
   The literal statement omits the hypothesis that $\varphi$ is satisfiable over $\mathcal{C}$. If $\varphi$ is unsatisfiable over $\mathcal{C}$ (for example $\varphi = \bot$ over all countable $0$-chains), then $g_\varphi(n, \mathcal{C}) = 0$ for every $n \in \mathbb{N}$, whereas $n^d \ge 1$ for all $n \ge 1$ and every $d \in \mathbb{N}$, so $g_\varphi(n, \mathcal{C}) \neq \Theta(n^d)$ for any $d \in \mathbb{N}$.
   - Counterexample: `Papers.arxiv_2605_18248.th_growth_unsat_counterexample` (`GrowthRate.lean`).
   - Repaired theorem: `Papers.arxiv_2605_18248.th_growth` (`GrowthRate.lean`), proving $g_\varphi(n, \mathcal{C}) = \Theta(n^d)$ with computable $d = \mathrm{minReparamDim}\,\mathcal{C}\,\varphi$ for every $\varphi$ satisfiable over $\mathcal{C}$.
