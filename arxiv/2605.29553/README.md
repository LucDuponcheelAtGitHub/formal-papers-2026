# Sharp Threshold for Hamilton Cycles in Randomly Perturbed Sparse Graphs

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: Sharp threshold for Hamilton cycles in randomly perturbed sparse graphs
- **Authors**: Guorui Ma, Zhifei Yan
- **Copyright**: Copyright © 2026 Guorui Ma and Zhifei Yan (retained by the original authors)
- **Source**: [https://arxiv.org/abs/2605.29553](https://arxiv.org/abs/2605.29553) (`arXiv:2605.29553v2`, submitted 29 May 2026; compiled source `HCbbl2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adapted formalization are provided without warranties of any kind (see Section 5 of the CC BY 4.0 Public License at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2605_29553.lean`, `Papers/arxiv_2605_29553/*.lean`, and `README.md`) is an AI-generated mathematical translation and formalization adapted from the preprint `arXiv:2605.29553v2`. All mathematical definitions, statements, and proofs have been formalized in Lean 4; no endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

This formalization establishes the sharp probability threshold for Hamilton cycles in randomly perturbed sparse graphs `G_α ∪ G(n, p)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms:

1. **Main Threshold (`thm_main`, `thm_main_of_forall`)**: Fix `ε > 0` and let `α : ℕ → ℝ` satisfy `0 < α n` eventually and `α n → 0` as `n → ∞`. Let `G n` be a sequence of `n`-vertex simple graphs with minimum degree `δ(G n) ≥ α n * n` eventually. If `p n ≥ (1 + ε) * log(1 / α n) / n` eventually, then `G n ⊔ R` with `R ~ G(V n, p n)` is Hamiltonian with probability tending to `1`.
   - When `(1 + ε) * log(1 / α n) ≥ log n + 2 * log (log n)` (including the bounded-`α n` regime discussed in Remark 5.2), Hamiltonicity follows from `G(V n, p n)` alone (`supercritical_log_regime`).
   - When `(1 + ε) * log(1 / α n) < log n + 2 * log (log n)`, a two-round sprinkling argument exposes `R₁ ~ G(V n, p₁ n)` with `p₁ n = (1 + ε/2) * log(1 / α n) / n`, establishes uniform random expansion properties `(E1)`–`(E3)` (`lem_expansion`), deduces that `G n ⊔ R₁` is a connected `n/4`-bounded `2`-expander (`connected_and_expander_of_union`), and sprinkles `R₂ ~ G(V n, p₂ n)` with `p₂ n = (ε/4) * log(1 / α n) / n` to hit Pósa's quadratic reservoir of boosters (`lem_posa`, `lem_sprinkling`).
2. **Sharpness (`bipartite_obstruction`, `bipartite_obstruction_of_lt_one`)**: When `α n → 0` and `α n * n → ∞`, for any fixed `η > 0` and `p n = max 0 ((1 - η) * log(1 / α n) / n)` (or `p n = (1 - η) * log(1 / α n) / n` when `0 < η < 1`), the complete bipartite graph `bipartiteCutGraph A B` with `|A| = ⌈α n * n⌉` and `|B| = n - |A|` satisfies `δ(G n) ≥ α n * n` eventually while `G n ⊔ R` is non-Hamiltonian with probability tending to `1` (by Chebyshev's inequality applied to the number of `B`-vertices having no `R`-neighbor inside `B`).

## Formalization Notes

### 1. Pósa's Booster Lemma (Lemma 2.1, Section 2)

#### Source Statement
In Section 2 (lines 192–196 of `HCbbl2.tex` in `arXiv:2605.29553v2`), Lemma 2.1 states:
> Let $G$ be a connected non-Hamiltonian graph on $n$ vertices. Suppose that for some integer $k$, $|N_G(X) \setminus X| \ge 2|X|$ for every $X \subseteq V(G)$, $|X| \le k$. Then $G$ has at least $(k + 1)^2 / 2$ boosters.

#### Boundary Cases and Amended Hypotheses
Two edge cases require additional hypotheses on $n$ and $k$:

1. **The case $k = 0$ and $n = 2$ ($G = K_2$)**: The complete graph $K_2$ on $2$ vertices is connected and non-Hamiltonian (under the standard convention that Hamilton cycles have length at least $3$). For $k = 0$, the only subset $X \subseteq V(K_2)$ with $|X| \le 0$ is $X = \emptyset$, which satisfies $|N_{K_2}(\emptyset) \setminus \emptyset| = 0 \ge 2 \cdot 0$. However, $K_2$ has no non-edges, so it has $0 < (0 + 1)^2 / 2 = 1/2$ boosters.
   - **Lean counterexample**: `Papers.arxiv_2605_29553.posa_counterexample_fin_two` (in [`Papers/arxiv_2605_29553/Tools.lean`](Papers/arxiv_2605_29553/Tools.lean), backed by `SimpleGraph.posa_k2_boundary_witness`).
   - **Amended hypotheses**: Assuming either $3 \le |V(G)|$ (`Papers.arxiv_2605_29553.lem_posa`) or $1 \le k$ (`Papers.arxiv_2605_29553.lem_posa_of_one_le`, where connectivity and $|N_G(\{v\}) \setminus \{v\}| \ge 2$ imply $|V(G)| \ge 3$) excludes $K_2$.

2. **Negative integer parameters $k \le -3$**: Because subset cardinalities $|X|$ are nonnegative, any integer $k \le -1$ makes the quantification over $|X| \le k$ vacuous. For example, on the $3$-vertex path graph $P_3$ (`SimpleGraph.pathGraph 3`), which is connected and non-Hamiltonian, taking $k = -3$ satisfies the expansion condition vacuously, yet $P_3$ has only $1$ non-edge (so at most $1$ booster), whereas $(k + 1)^2 / 2 = (-2)^2 / 2 = 2$.
   - **Lean counterexample**: `Papers.arxiv_2605_29553.posa_counterexample_neg_int` (in [`Papers/arxiv_2605_29553/Tools.lean`](Papers/arxiv_2605_29553/Tools.lean)).
   - **Amended hypothesis**: Restricting $k \in \mathbb{N}$ ($0 \le k$) in `lem_posa` and `lem_posa_of_one_le` excludes negative integers.

### 2. Positivity Domain in Theorem 1.1 (Section 1)

In `Papers.arxiv_2605_29553.thm_main` and `Papers.arxiv_2605_29553.thm_main_of_forall`, the standard domain positivity condition `0 < α n` (eventually) is stated explicitly so that `Real.log (1 / α n)` is evaluated on positive arguments rather than relying on Lean's totalized `Real.log 0 = 0`.

### 3. Probability Domain in Proposition 5.1 (Section 5)

In Section 5, Proposition 5.1 (Bipartite obstruction) states the edge probability as $p = (1 - \eta)\log(1/\alpha)/n$ for any fixed $\eta > 0$, which becomes negative when $\eta > 1$. To ensure the edge probability lies in $[0, 1]$, the formalization provides two versions in [`Papers/arxiv_2605_29553/Sharpness.lean`](Papers/arxiv_2605_29553/Sharpness.lean):
- `Papers.arxiv_2605_29553.bipartite_obstruction` accepts any `η > 0` and clamps the lower endpoint via `max 0 ((1 - η) * Real.log (1 / α n) / n)`;
- `Papers.arxiv_2605_29553.bipartite_obstruction_of_lt_one` assumes `0 < η` and `η < 1`, under which `(1 - η) * Real.log (1 / α n) / n` lies directly in `[0, 1]` for all sufficiently large `n`.

## Section-to-Module Mapping

| Source Section (`HCbbl2.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Theorem 1.1), Section 4 (Claim 4.1, Proof of Theorem 1.1), Section 5 (Remark 5.2) | [`Papers/arxiv_2605_29553/MainTheorem.lean`](Papers/arxiv_2605_29553/MainTheorem.lean) | `connected_and_expander_of_union`, `supercritical_log_regime`, `thm_main`, `thm_main_of_forall`, `thm_main_intended_witness`, `thm_main_bounded_alpha_witness` |
| Section 2 (Lemma 2.1, Lemma 2.2) | [`Papers/arxiv_2605_29553/Tools.lean`](Papers/arxiv_2605_29553/Tools.lean) | `lem_posa`, `lem_posa_of_one_le`, `posa_counterexample_fin_two`, `posa_counterexample_neg_int`, `lem_posa_intended_witness`, `lem_sprinkling_eventually`, `lem_sprinkling`, `lem_sprinkling_of_isBigO`, `lem_sprinkling_intended_witness` |
| Section 3 (Lemma 3.1, Properties `(E1)`–`(E3)`, Claims 3.2–3.4) | [`Papers/arxiv_2605_29553/Expansion.lean`](Papers/arxiv_2605_29553/Expansion.lean) | `HasExpansionPropE1`, `HasExpansionPropE2`, `HasExpansionPropE3`, `claim_e1`, `claim_e2`, `claim_e3`, `lem_expansion`, `lem_expansion_intended_witness` |
| Section 5 (Proposition 5.1, Bipartite obstruction) | [`Papers/arxiv_2605_29553/Sharpness.lean`](Papers/arxiv_2605_29553/Sharpness.lean) | `bipartiteCutGraph`, `bipartiteCutGraph_minDegree_ge`, `not_isHamiltonian_sup_of_isolated_in_part`, `isolatedInPart`, `integral_isolatedInPart`, `variance_isolatedInPart_le`, `probReal_isolatedInPart_le_half`, `bipartite_obstruction`, `bipartite_obstruction_of_lt_one`, `bipartite_obstruction_intended_witness` |
| Top-level export | [`Papers/arxiv_2605_29553.lean`](Papers/arxiv_2605_29553/) | Re-exports all four paper modules |

## Building

```bash
lake build
```
