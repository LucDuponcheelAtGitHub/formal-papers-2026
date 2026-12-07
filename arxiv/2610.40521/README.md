# Directed Cut-Query Complexity of Finding a King (`arXiv:2610.40521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete Lean 4 formalization of Ziad Ismaili Alaoui, Oded Lachish, and Nikhil S. Mande,
*Directed Cut-Query Complexity of Finding a King* (`arXiv:2610.40521v1`, `cs.CC` / `math.CO`, 2026).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies or missing hypotheses were found in the compiled source
(`main.tex`, `arXiv:2610.40521v1`). Every theorem, lemma,
proposition, observation, and corollary in Sections 1–4 is formalized with its exact published
hypotheses and conclusions.

- **Logarithm base in Theorem 13 (`main.tex:232-279`)**: The proof in
  `main.tex:275-278` uses $\log(R + 1) \ge \log(n / 8) = \log n - \log 8 \ge \log n - 3$ together
  with $\log(nR + 1) \le \log(n^2) = 2 \log n$. Since $8 = 2^3 < e^3$, the inequality
  $\log 8 \le 3$ holds for the natural logarithm `Real.log` (as well as base-$2$ logarithms), so
  `ddcKing_odd_lower_bound` is stated and proved directly using `Real.log` without any change of
  constants.

## Source & Attribution

- **Title**: *Directed Cut-Query Complexity of Finding a King*
- **Author(s)**: Ziad Ismaili Alaoui, Oded Lachish, Nikhil S. Mande
- **Copyright**: Copyright © 2026 Ziad Ismaili Alaoui, Oded Lachish, Nikhil S. Mande (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.40521 (`arXiv:2610.40521v1`); arXiv cs.CC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

In the deterministic directed cut-query model on an $n$-vertex tournament $T$, each adaptive query
specifies a vertex subset $S \subseteq [n]$ and returns $c_T(S) = |\{(u, v) \in S \times ([n] \setminus S) : u \to v\}|$.
The paper proves that the deterministic directed cut-query complexity $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n)$
of finding a king in an $n$-vertex tournament is $\Theta(n)$:
$$\frac{n}{3} < \mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \le n - 1$$
for all sufficiently large $n$ (and more sharply $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) \ge (1/2 - \varepsilon)n$
for every $\varepsilon > 0$ and all sufficiently large $n$).

The proof proceeds in three stages:
1. **Structural equivalence with maximum-outdegree search**: Because $c_T(S) = \sum_{v \in S} d_T^+(v) - \binom{|S|}{2}$,
   deterministic cut-query algorithms cannot distinguish tournaments with identical labelled outdegree vectors.
   Using directed triangle reversals to preserve outdegrees while arranging vertex covering, the authors show
   that every correct deterministic cut-query algorithm for $\mathrm{KING}_n$ must output a maximum-outdegree
   vertex ($\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) = \mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$), and $n - 1$
   singleton queries suffice.
2. **Adversarial degree-perturbation lower bound**: For odd $n \ge 17$, starting from a regular tournament
   of outdegree $(n-1)/2$, a pigeonhole argument on $\{0, 1, \dots, \lfloor n/8 \rfloor\}^n$ produces a nonzero
   kernel perturbation $z \in \mathbb{Z}^n$ orthogonal to the all-ones vector and all $q$ queried indicator rows
   whenever $(R+1)^n > (nR+1)^{q+1}$. Landau's score-sequence theorem realizes the perturbed degree vector in
   $[n/4, 3n/4]$, and the covering lemma produces an indistinguishable tournament where the algorithm's output
   is covered and hence not a king. Sink-padding monotonicity extends the bound from odd $n$ to all $n$.
3. **Two-party communication simulation**: Under any partition of unordered vertex pairs between Alice and Bob,
   each directed cut query can be simulated in $2 \lceil \log_2(\binom{n}{2} + 1) \rceil$ bits, yielding an
   alternative $\Omega(n)$ reduction from the $\Omega(n \log n)$ deterministic communication lower bound for $\mathrm{MOD}_n$.

## Module Structure

- `Papers/arxiv-2610.40521.lean` — Root export module importing all submodules.
- `Papers/arxiv-2610.40521/Defs.lean` — Directed cut-query functional `cutCount`, vertex covering `Covers`,
  realizability `IsRealizableOutDegree`, maximum outdegree `IsMaxOutDegree`, deterministic decision trees
  `CutQueryTree`, correctness predicates `SolvesKing` / `SolvesMod`, and query complexities `ddcKing` / `ddcMod`.
- `Papers/arxiv-2610.40521/Structure.lean` — Section 2: cut-degree identity, query indistinguishability,
  covering and triangle-reversal constructions, universal kings, $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n) = \mathrm{D}_{\mathrm{dc}}(\mathrm{MOD}_n)$,
  and the $n - 1$ upper bound.
- `Papers/arxiv-2610.40521/LowerBound.lean` — Sections 1 & 3: Landau's criterion, realizability on $[n/4, 3n/4]$,
  pigeonhole kernel vectors, odd-$n$ regular-tournament lower bound, sink-padding monotonicity, and the main
  $\Theta(n)$ theorem.
- `Papers/arxiv-2610.40521/Communication.lean` — Section 4: edge-partitioned two-party protocols `EdgeCommProtocol`,
  cut-query simulation `simulateCutQuery`, and non-vacuity tournament witnesses.

## Correspondence with Source (`arXiv:2610.40521v1`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2610_40521.*`) | Module |
|:--- |:--- |:--- |
| Cut query $c_T(S)$ & $\mathrm{D}_{\mathrm{dc}}(\mathrm{KING}_n)$ (§1) | `cutCount`, `CutQueryTree`, `SolvesKing`, `ddcKing` | `Defs.lean` |
| Theorem 1 (§1) | `ddcKing_main` | `LowerBound.lean` |
| $(1/2 - \varepsilon)n$ lower bound (§1, §3.3) | `ddcKing_asymptotic_half` | `LowerBound.lean` |
| Lemma 2 (§2) | `cutQueryTree_eval_eq_of_outDegree_eq`, `cutQueryTree_trace_eq_of_outDegree_eq` | `Structure.lean` |
| Cut-degree identity (Equation (1), §2) | `cutCount_add_choose_two`, `cutCount_eq_sum_outDegree_sub` | `Structure.lean` |
| Definition 3 (Covering, §2) | `Covers` | `Defs.lean` |
| Observation 4 (§2) | `Covers.not_isKing` | `Structure.lean` |
| Covering degree bound (Equation (2), §2) | `exists_covers_of_not_isKing`, `Covers.outDegree_lt`, `exists_outDegree_gt_of_not_isKing` | `Structure.lean` |
| Observation 5 (§2) | `reverseTriangle`, `reverseTriangle_isTournament`, `reverseTriangle_outDegree` | `Structure.lean` |
| Lemma 6 (§2) | `exists_realization_covers_of_lt` | `Structure.lean` |
| Corollary 7 (§2) | `forall_realization_isKing_iff_max` | `Structure.lean` |
| Corollary 8 (§2) | `solvesKing_iff_solvesMod`, `ddcKing_eq_ddcMod` | `Structure.lean` |
| Proposition 9 (§2) | `exists_solvesKing_queries_le`, `ddcKing_le_sub_one` | `Structure.lean` |
| Theorem 10 (§3.1) | `landau_score_criterion` | `LowerBound.lean` |
| Lemma 11 (§3.1) | `realizable_of_middle_bounds` | `LowerBound.lean` |
| Lemma 12 (§3.2) | `exists_nonzero_kernel_vec` | `LowerBound.lean` |
| Theorem 13 (§3.2) | `ddcKing_odd_lower_bound` | `LowerBound.lean` |
| Lemma 14 (§3.3) | `ddcKing_mono_succ` | `LowerBound.lean` |
| Communication simulation (§4) | `EdgePartition`, `EdgeCommProtocol`, `simulateCutQuery`, `ddcKing_comm_simulation_bound` | `Communication.lean` |
