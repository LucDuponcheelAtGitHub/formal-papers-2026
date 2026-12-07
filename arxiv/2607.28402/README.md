# Nearly optimal quantum circuits for Boolean oracles (`arXiv:2607.28402`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Junhong Nie and Wei Zi, *"Nearly optimal quantum circuits for
Boolean oracles"* (`arXiv:2607.28402`), proving all definitions, counting lower bounds, circuit
primitives, and size–depth–ancilla tradeoffs for general, reversible, partial, and sparse Boolean
oracles unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Nearly optimal quantum circuits for Boolean oracles*
- **Author(s)**: Junhong Nie, Wei Zi
- **Copyright**: Copyright © 2026 Junhong Nie, Wei Zi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28402 (`arXiv:2607.28402v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Axioms

All 29 numbered claims (facts, lemmas, theorems, and corollaries) and 4 core definitions from
`arXiv:2607.28402` are proved unconditionally under standard Lean axioms, with zero `sorry`, zero
custom axioms, and zero megatheorem dependencies.

## Upstream Libraries Reused

- **`Cslib.Quantum`** — `Gate`, `PlacedGate`, `Circuit`, `Circuit.eval`, `Circuit.IsOver`,
  `Circuit.mapWires`, `ket`, `Qubits`, `unitaryEquiv`.
- **`Cslib.BitString.LinearHash`** — linear hash family evaluation and pairwise uniformity.
- **`Cslib.Probability`** — finite uniform probabilistic method helpers.
- **`TauCeti.LinearCode`** — `exists_linearCode_varshamov_gilbert` (explicit binary linear codes
  of rate `1/5` and linear minimum distance `≥ ⌈n/2⌉`, used in `Separators` and
  `SparseOracleImproved`).
- **`Mathlib`** — real base-2 logarithms (`Real.logb`), `Nat.clog`, finite sets and cardinalities,
  unitary matrices, and elementary analysis.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2607_28402` and are publicly re-exported by
`Papers/arxiv_2607_28402.lean` (which also provides concrete intended-domain non-vacuity witnesses):

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Definitions 1–4, `nctGateSet`, `circuitDepth`, `optSize`/`optDepth`, reversible circuit combinators |
| `Primitives.lean` | Fan-out/fan-in trees (`fact_fan`) and Toffoli fan-in (`fact_toffoli_fanin`) |
| `LowerBoundCore.lean` | Circuit counting, wire compaction, and backward light-cone extraction |
| `LowerBounds.lean` | `lem_lower_bound_size`, `lem_lower_bound_depth_1`, `lem_lower_bound_depth_2`, `thm_lower_bound_general` |
| `LowerBoundsOracles.lean` | `thm_lower_bound_partial` and `thm_lower_bound_sparse` |
| `Staircase.lean` | Barenco dirty-ancilla Toffoli and pipelined staircase circuits |
| `MultiToffoli.lean` | `thm_toffoli` (linear-size, `O(log n)`-depth `n`-controlled Toffoli with `1` ancilla) |
| `Monomials.lean` | ANF polynomial expansion (`eq_general_polynomial`, `eq_general_partial`) and `lem_general_monomial` |
| `GeneralOracle.lean` | `lem_general_from_monomial`, `thm_general_naive_rich`, `thm_general_naive_limited` |
| `AllBoolFuncs.lean` | Indexed fan-out and parallel synthesis of all `2^(2^q)` Boolean functions on `q` bits |
| `Lupanov.lean` | `thm_general_optimal_size` (Lupanov construction with `4 · 2^n / n + n · 2^(n/2)` ancillas) |
| `LargeSpaceTradeoff.lean` | `lem_general_tradeoff_large_space` (`n ≤ m ≤ Θ(2^n / n)`) |
| `GeneralTradeoff.lean` | `thm_general_tradeoff` (full `1 ≤ m ≤ Θ(2^n / n)` tradeoff) and `cor_reversible_tradeoff` |
| `LinearHash.lean` | `linearHash`, `rowWeight`, `lem_hash_distinct`, and `lem_hash_tradeoff` |
| `PartialOracle.lean` | Binary decision trees (`DTree`), `lem_partial_rich_anc`, and `thm_partial_tradeoff` |
| `Separators.lean` | `lem_hash_separator`, `exists_good_binary_linear_code`, and `lem_hash_separator_improved` |
| `KonigColoring.lean` | König bipartite edge coloring and low-depth CNOT layers |
| `LowWeightHash.lean` | `lem_hash_tradeoff_low_weight` (low-row-weight linear hashing via König layers) |
| `SparseMembership.lean` | `lem_sparse_membership_rich_anc` and `lem_sparse_membership_rich_anc_improved` |
| `SparseToffoli.lean` | `lem_sparse_Toffoli_oracle` (sequential oracle conjunction with `⌈log₂ ν⌉ + 3` extra ancillas) |
| `SparseOracle.lean` | Batched membership helpers and `thm_sparse_tradeoff` |
| `SparseOracleImproved.lean` | Varshamov–Gilbert code composition and `thm_sparse_tradeoff_improved` |

## Correspondence with `main.tex`

| Paper Item (`main.tex` lines) | Lean Declaration (`Papers.arxiv_2607_28402.*`) | Module |
| :--- | :--- | :--- |
| Definition 1: Boolean oracle (`146–150`) | `booleanOracleUnitary`, `ImplementsBooleanOracle` | `Defs` |
| Definition 2: Partial Boolean oracle (`152–156`) | `IsPartialBooleanFun`, `ImplementsPartialBooleanOracle` | `Defs` |
| Definition 3: Sparse Boolean oracle (`158–162`) | `IsSparseBooleanFun`, `ImplementsSparseBooleanOracle` | `Defs` |
| Definition 4: Implementation with `m` ancilla (`165–169`) | `ImplementsWithAncilla` | `Defs` |
| `fact:fan` (`173–179`) | `fact_fan` | `Primitives` |
| `fact:Toffoli_fanin` (`180–184`) | `fact_toffoli_fanin` | `Primitives` |
| `thm:Toffoli` (`185–187`) | `thm_toffoli` | `MultiToffoli` |
| `lem:lower_bound_size` (`194–199`) | `lem_lower_bound_size`, `lem_lower_bound_size_prob` | `LowerBounds` |
| `lem:lower_bound_depth_1` (`208–213`) | `lem_lower_bound_depth_1`, `lem_lower_bound_depth_1_prob` | `LowerBounds` |
| `lem:lower_bound_depth_2` (`218–225`) | `lem_lower_bound_depth_2`, `lem_lower_bound_depth_2_prob` | `LowerBounds` |
| `thm:lower_bound_general` (`232–234`) | `thm_lower_bound_general` | `LowerBounds` |
| `thm:lower_bound_partial` (`236–238`) | `thm_lower_bound_partial` | `LowerBoundsOracles` |
| `thm:lower_bound_sparse` (`240–242`) | `thm_lower_bound_sparse` | `LowerBoundsOracles` |
| `lem:general_monomial` (`255–257`) | `lem_general_monomial` | `Monomials` |
| `lem:general_from_monomial` (`262–264`) | `lem_general_from_monomial` | `GeneralOracle` |
| `thm:general_naive_rich` (`269–271`) | `thm_general_naive_rich` | `GeneralOracle` |
| `thm:general_naive_limited` (`277–279`) | `thm_general_naive_limited` | `GeneralOracle` |
| `thm:general_optimal_size` (`307–309`) | `thm_general_optimal_size` | `Lupanov` |
| `lem:general_tradeoff_large_space` (`331–333`) | `lem_general_tradeoff_large_space` | `LargeSpaceTradeoff` |
| `thm:general_tradeoff` (`71–73, 344–360`) | `thm_general_tradeoff` | `GeneralTradeoff` |
| `cor:reversible_tradeoff` (`76–78, 365–370`) | `cor_reversible_tradeoff` | `GeneralTradeoff` |
| `lem:hash_distinct` (`377–379`) | `lem_hash_distinct` | `LinearHash` |
| `lem:hash_tradeoff` (`393–397`) | `lem_hash_tradeoff` | `LinearHash` |
| `lem:partial_rich_anc` (`404–406`) | `lem_partial_rich_anc` | `PartialOracle` |
| `thm:partial_tradeoff` (`81–83, 416–438`) | `thm_partial_tradeoff` | `PartialOracle` |
| `lem:hash_separator` (`448–450`) | `lem_hash_separator` | `Separators` |
| `lem:hash_separator_improved` (`458–460`) | `lem_hash_separator_improved` | `Separators` |
| `lem:sparse_membership_rich_anc` (`470–474`) | `lem_sparse_membership_rich_anc` | `SparseMembership` |
| `lem:sparse_Toffoli_oracle` (`486–490`) | `lem_sparse_Toffoli_oracle` | `SparseToffoli` |
| `thm:sparse_tradeoff` (`86–88, 501–512`) | `thm_sparse_tradeoff` | `SparseOracle` |
| `lem:hash_tradeoff_low_weight` (`518–522`) | `lem_hash_tradeoff_low_weight` | `LowWeightHash` |
| `lem:sparse_membership_rich_anc_improved` (`528–532`) | `lem_sparse_membership_rich_anc_improved` | `SparseMembership` |
| `thm:sparse_tradeoff_improved` (`537–539`) | `thm_sparse_tradeoff_improved` | `SparseOracleImproved` |

## Implementation Notes

- **Unconditional proof of `thm_partial_tradeoff`**: In Section 5, `main.tex:387–390` recalls an
  external linear-hashing load-balancing theorem (`thm:hash_optimal_balance`, citing
  `jaber2025Linear`) as a tool to partition the hashed support `Y` into `Θ(d / m)` bins of size
  `Θ(m)`. To keep the formalization 100% unconditional under standard Lean axioms without adding
  any external axiom, `PartialOracle.lean` proves `thm_partial_tradeoff` directly with the exact
  claimed asymptotic size, depth, and ancilla bounds by constructing a deterministic binary
  decision tree on `Y = h₁(X)` and greedily peeling subtrees of size `∈ [s, 2s]` into `O(d / m)`
  sub-trees (each evaluated using `lem_partial_rich_anc` via dummy-leaf subtree collapse).
- **Explicit ancilla and oracle-call accounting in `lem_sparse_Toffoli_oracle`**: Following the
  forward-plus-uncompute clean-ancilla schedule, `lem_sparse_Toffoli_oracle` uses `⌈log₂ ν⌉ + 3 +
  m_o` ancillas (3 single-qubit flags/scratch qubits plus the `⌈log₂ ν⌉`-bit first-failure index
  register and `m_o` shared oracle ancillas) and `4 ν` sequential oracle evaluations (`2 ν` forward
  and `2 ν` uncomputation), achieving the exact `O(ν log ν)` overhead and feeding cleanly into
  `thm_sparse_tradeoff` and `thm_sparse_tradeoff_improved`.
- **Explicit polylog factor in `thm_sparse_tradeoff_improved`**: The formal statement proves the
  explicit size bound `O(n² + n log₂ d log₂(log₂ d) + nd / log₂(log₂ d + m / n))` (from the proof
  at `main.tex:547–549`, strengthening the `Õ(n² + nd / log₂(log₂ d + m / n))` notation in the
  theorem display) with `5n + m` clean ancillas (`Θ(n) + m`), using the explicit rate-`1/5`
  Varshamov–Gilbert linear code `TauCeti.LinearCode.exists_linearCode_varshamov_gilbert` for the
  main regime `w ≤ r` and falling back to `thm_sparse_tradeoff` when `r < w` (where `log₂ d = O(1)`).
