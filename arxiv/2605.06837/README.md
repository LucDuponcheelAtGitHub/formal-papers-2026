# The Strong and Doubly Metric Dimensions of Johnson and Kneser Graphs (`arXiv:2605.06837v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jozef Kratica, Mirjana Čangalović, and Vera Kovačević-Vujčić,
*The strong and doubly metric dimensions of Johnson and Kneser graphs* (`arXiv:2605.06837v1`).

## Formalization Notes

All main theorems, propositions, lemmas, observations, and corollaries in Sections 2 and 3 of
`arXiv:2605.06837v1` (`paper.tex`) hold as stated. In the
introductory review of Kneser graphs in Subsection 1.2 (under the standing assumption that $n$ and
$k$ are positive integers with $n > k$, `paper.tex` line 274), two $k = 1$ boundary specializations
require $k \ge 2$ (a condition that the authors state explicitly in Theorem 6,
`paper.tex` line 426):

1. **Connectedness of $K_{n,k}$ at $(n, k) = (2, 1)$ (`paper.tex` line 305)**:
   - *Source text*: "Kneser graph is connected only if $n > 2 \cdot k$".
   - *Boundary note*: When $k = 1$ and $n = 2$ ($n > k \ge 1$, $n = 2k$), the Kneser graph
     $K_{2,1}$ on $1$-subsets of $\{1, 2\}$ is isomorphic to $K_2$ and is therefore connected
     despite $n \not> 2k$.
   - *Formalization*: `Papers.arxiv_2605_06837.connected_kneserGraph` proves sufficiency of
     $n > 2k$ for all $k \ge 1$, `Papers.arxiv_2605_06837.connected_kneserGraph_iff` proves the
     equivalence with $n > 2k$ for $k \ge 2$ and $n > k$, and
     `Papers.arxiv_2605_06837.connected_kneserGraph_fin_two_one` (`JohnsonKneserPrelim.lean`)
     records the $(n, k) = (2, 1)$ counterexample.

2. **Diameter and strong resolving graph of $K_{n,k}$ at $k = 1$ (`paper.tex` lines 317–324, Eq. `\eqref{diam2}`)**:
   - *Source text*: From $\mathrm{Diam}(K_{n,k}) = \lceil \frac{k - 1}{n - 2k} \rceil + 1$
     (`\eqref{diam1}`, Valencia-Pabon & Vera, *Discrete Mathematics* 305 (2005), 383–385), lines
     317–324 write: "Consequently, if $n \ge 3k - 1$ then $\mathrm{Diam}(K_{n,k}) = 2$"
     (`\eqref{diam2}`) and "$(K_{n,k})_{\mathrm{SR}} = \overline{K_{n,k}}$".
   - *Boundary note*: When $k = 1$ and $n \ge 3$ (which satisfies $n > k \ge 1$, $n > 2k$, and
     $n \ge 3k - 1 = 2$), formula `\eqref{diam1}` evaluates to
     $\lceil 0 / (n - 2) \rceil + 1 = 1 \ne 2$ since $K_{n,1} \cong K_n$ is complete of diameter
     $1$, and consequently $(K_{n,1})_{\mathrm{SR}} = K_{n,1} \ne \overline{K_{n,1}}$ (in Theorem 6, `paper.tex` line 426, the condition $k \ge 2$ is included explicitly).
   - *Formalization*: `Papers.arxiv_2605_06837.diam_kneserGraph_eq_two` (`JohnsonKneserPrelim.lean`)
     and `Papers.arxiv_2605_06837.strongResolvingGraph_kneserGraph` (`StrongMetric.lean`) include
     the sharp hypothesis `2 ≤ k`, paired with the $(n, k) = (3, 1)$ counterexamples
     `Papers.arxiv_2605_06837.diam_kneserGraph_fin_three_one` and
     `Papers.arxiv_2605_06837.strongResolvingGraph_kneserGraph_fin_three_one_ne_compl`.

## Source & Attribution

- **Title**: *The strong and doubly metric dimensions of Johnson and Kneser graphs*
- **Author(s)**: Jozef Kratica, Mirjana Čangalović, Vera Kovačević-Vujčić
- **Copyright**: Copyright © 2026 Jozef Kratica, Mirjana Čangalović, Vera Kovačević-Vujčić (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06837 (`arXiv:2605.06837v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.06837v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, properties, lemmas, propositions, theorems, observations,
corollaries, integer linear programming formulations, and small-parameter Kneser graph values in
Sections 1–3 of `arXiv:2605.06837v1` are proved under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved conjecture
hypotheses. All results are stated inside `namespace Papers.arxiv_2605_06837` on canonical
`Mathlib` and `PaperLib` graph carriers (`SimpleGraph`, `SimpleGraph.johnsonGraph`,
`SimpleGraph.kneserGraph`, `SimpleGraph.metricDim`, `SimpleGraph.edgeMetricDim`,
`SimpleGraph.mixedMetricDim`, `SimpleGraph.vertexCoverNum`, and `SimpleGraph.indepNum`).

Empirical solver runtime measurements (Gurobi 13.0 CPU wall-clock times reported in the last column
of Table 1 and in the prose of Observations 1 and 2) are hardware benchmark metadata outside
mathematical scope; every mathematical invariant value, upper bound, and explicit doubly metric
basis reported from those computations (`K_{7,3} = 30`, `K_{9,4} = 115`, `K_{10,4} = 182`,
`K_{11,5} = 425`, `K_{12,5} = 756`, `K_{13,5} ≤ 1122`, $4 \le n \le 14$ for $J_{n,2}$,
$6 \le n \le 14$ for $K_{n,2}$, and $\psi(K_{5,2}) = 3$) is proved constructively in Lean 4 under
standard Lean axioms. Minor $k = 1$ boundary specializations in Subsection 1.2 are documented in
`## Formalization Notes`.

## Module Map

- `Papers/arxiv_2605_06837.lean`: top-level umbrella module re-exporting the formalization.
- `Papers/arxiv_2605_06837/Basic.lean`: Section 1 and Subsection 1.1 — strong resolving sets,
  `strongMetricDim`, Gallai's identity, `MutuallyMaximallyDistant`, `strongResolvingGraph`,
  Oellermann–Peters-Fransen's theorem (`strongMetricDim_eq_vertexCoverNum`), doubly resolving sets,
  `doublyMetricDim`, `equidistantDim`, and exact binary ILP formulations
  (`strongMetricDim_eq_sInf_ilp`, `doublyMetricDim_eq_sInf_ilp`).
- `Papers/arxiv_2605_06837/JohnsonKneserPrelim.lean`: Subsection 1.2 — Johnson and Kneser metric
  properties, regularity, connectedness, $k = 2$ complement distance, Stahl's intersection bounds,
  Valencia-Pabon & Vera distance/diameter formulas, Erdős–Ko–Rado independence number, and the
  explicit Bailey–Cameron resolving set `baileyCameronSet`.
- `Papers/arxiv_2605_06837/MetricDimension.lean`: Subsection 1.2 — Bailey–Cameron exact metric
  dimension $\beta(J_{n,2}) = \beta(K_{n,2}) = \lceil 2n / 3 \rceil$ for $n \ge 6$.
- `Papers/arxiv_2605_06837/LiteratureBounds.lean`: Subsection 1.2 — upper bound
  $\beta(J_{n,k}) \le \lfloor k(n + 1)/(k + 1) \rfloor$ ($k \ge 3$, $n \ge 2k$), equidistant
  dimensions of $J_{n,2}$, $K_{n,2}$, $J_{2k,k}$ (odd $k \ge 3$), and $J_{n,3}$ ($n \ge 9$), and
  exact edge and mixed metric dimensions of $J_{n,2}$ ($n \ge 5$).
- `Papers/arxiv_2605_06837/StrongMetric.lean`: Section 2 — mutual maximal distance characterization
  in $J_{n,k}$, $(J_{n,k})_{\mathrm{SR}} = K_{n,k}$, exact strong metric dimension
  $\beta_S(J_{n,k}) = \binom{n - 1}{k}$, $(K_{n,k})_{\mathrm{SR}} = \overline{K_{n,k}}$ for
  $k \ge 2$ and $n \ge 3k - 1$, and exact strong metric dimension
  $\beta_S(K_{n,k}) = \binom{n}{k} - \lfloor n / k \rfloor$.
- `Papers/arxiv_2605_06837/StrongMetricTable.lean`: Section 2 (Table 1) — exact vertex and edge
  counts for $K_{7,3}, K_{9,4}, K_{10,4}, K_{11,5}, K_{12,5}, K_{13,5}$, exact value
  $\beta_S(K_{7,3}) = 30$, and constructive upper bounds for the remaining rows.
- `Papers/arxiv_2605_06837/StrongMetricTableDelsarte.lean`: Section 2 (Table 1) — spectral Delsarte
  linear-programming bound on the Johnson association scheme and Wilson $3$-intersecting / partition
  proofs of $\beta_S(K_{10,4}) = 182$ and $\beta_S(K_{12,5}) = 756$.
- `Papers/arxiv_2605_06837/StrongMetricTableExact.lean`: Section 2 (Table 1) — symmetry reduction
  and kernel-verified clique-cover coloring proofs of $\beta_S(K_{9,4}) = 115$ and
  $\beta_S(K_{11,5}) = 425$, together with the combined summary `table1_exact_values_and_bound`.
- `Papers/arxiv_2605_06837/DoublyMetric.lean`: Section 3 — exact doubly metric dimensions
  $\psi(J_{n,2}) = \lceil 2n / 3 \rceil$ for $n \ge 4$ (`n ≥ 15` and `4 ≤ n ≤ 14`),
  $\psi(K_{n,2}) = \lceil 2n / 3 \rceil$ for $n \ge 6$ (`n ≥ 15` and `6 ≤ n ≤ 14`),
  $\psi(K_{5,2}) = 3$ with explicit basis `petersenDoublyBasis`, and intended-domain witnesses.
