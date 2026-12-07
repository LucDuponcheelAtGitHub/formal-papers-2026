# Formalization of *New bounds for (weak) sequenceability in $\mathbb{Z}_k$* (`arXiv:2602.19989v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Simone Costa and Stefano Della Fiore's paper improving
sequenceability and $t$-weak sequenceability bounds in cyclic groups $\mathbb{Z}_k$ via modular
rectification and a one-shot probabilistic rearrangement scheme.

Verified completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with no additional axioms and zero `sorry`s. Six minor statement discrepancies in the source
preprint are documented with formal counterexamples under standard Lean axioms in
[Formalization Notes](#formalization-notes) and [`Errata.lean`](Papers/arxiv_2602_19989/Errata.lean), and repaired faithfully across the
downstream modules.

## Source & Attribution

- **Title**: *New bounds for (weak) sequenceability in $\mathbb{Z}_k$*
- **Author(s)**: Simone Costa, Stefano Della Fiore
- **Copyright**: Copyright © 2026 Simone Costa, Stefano Della Fiore (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.19989 (`arXiv:2602.19989v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results & Source Mapping

All paper-level declarations live inside `namespace Papers.arxiv_2602_19989` and are stated on
shared canonical definitions (`Finset.IsOrdering`, `Finset.IsSequenceable`,
`Finset.IsWeakSequenceable`, `Finset.HasDistinctPartialSumOrdering`, `Finset.addDim`,
`AddDissociated`, and `ProbabilityTheory.IsEventDependencyDigraph`).

| Source item (`new.tex`) | Lean declaration(s) | Notes |
| :--- | :--- | :--- |
| Conjecture 1.1 (`conj:main`, L132–134) | `PaperLib`: `ZMod.GrahamConjectureAt`, `ZMod.GrahamConjecture`; `Papers.arxiv_2602_19989.partial_grahamConjecture_of_le_exp_cbrt` | Proves the partial bound $\lvert A\rvert \le \exp(c(\log p)^{1/3})$ toward Graham's conjecture |
| Theorem 1.2 (`thm:mainBK`, L143–149) | `Papers.arxiv_2602_19989.thm_mainBK` | Deduced from `thm_mainClassic` for large primes $p$ |
| Theorem 1.3 (`thm:mainClassic`, L155–161) | `Papers.arxiv_2602_19989.thm_mainClassic` | Sequenceability for $\lvert A\rvert \le \exp(c(\log p)^{1/3})$, $p = k.\mathrm{minFac}$ |
| Theorem 1.4 (`thm:main2`, L174–180) | `Papers.arxiv_2602_19989.thm_main2` | $t$-weak sequenceability for $t \le \exp(c(\log p)^{1/4})$ under proper-prefix `Finset.IsWeakSequenceable` (Erratum 1) |
| Rectification Lemma (L216–236) | `Papers.arxiv_2602_19989.rectification_sqrt_log`, `rectification_max`, `rectification_sqrt_log_eight`, `rectification_max_eight` | Uses `ZMod.exists_units_smul_valMinAbs_lt_div_of_addDim_lt_sqrt_log` / `_max` |
| Structure Theorem (`prop:structure`, L237–256) | `Papers.arxiv_2602_19989.StructureDecomposition`, `exists_structureDecomposition_sqrt_log`, `exists_structureDecomposition_max` | Includes explicit threshold `p₀ ≤ k.minFac` (Erratum 4) |
| Proposition (`prop:ordering-P-N`, L262–272) | `Papers.arxiv_2602_19989.ordering_P_N`, `ordering_P_N_int`, `ordering_P_N_neg`, `ordering_P_N_zero`, `exists_ordered_P_N_of_structure` | Includes `-δ ∉ N` and symmetric `δ < 0` handling (Erratum 2) and `s = 0` bridge |
| Splitting Lemma (`splittinglemma`, L278–287) | `Finset.addDissociated_splitting_prob_le`, `Finset.addDissociated_splitting_prob_le_quarter`; `Papers.arxiv_2602_19989.splitting_prob_le` | Uniform balanced 4-partition anti-concentration |
| Endpoint Acceptability (`lemm:permissible`, L326–341) | `Papers.arxiv_2602_19989.acceptableHead_uniformOn_ge`, `acceptableTail_fourthQuarter_uniformOn_ge`, `acceptableHead_and_tail_uniformOn_ge` | Uses suffix acceptability on reversed terminal fourth quarter (Erratum 3) |
| Adjacent Permissibility (L343–344) | `Papers.arxiv_2602_19989.card_permissiblePairs_ge`, `permissiblePairs_uniformOn_ge` | $\ge 1/2$ fraction of pairs are $K$-permissible (with left-block reversal, Erratum 3) |
| Lovász Local Lemma (`lem:LLL`, L348–353) | `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos` | Uses Erdős–Lovász criterion $e P (D + 1) \le 1$ (Erratum 5) |
| One-Shot Lemma (`lem:oneshot`, L358–443) | `Papers.arxiv_2602_19989.lem_oneshot`, `oneShot_exists_weakSequencing`, `oneShot_exists_sequencing` | Directly takes `(p, n)` with `Y_j^±`-avoidance (Erratum 6); covers both `s = 1` and `2 ≤ s` bounds (`OneShotTypeII`, `OneShotTypeI`, `OneShotControl`) |

Non-vacuity witnesses on concrete non-degenerate subsets are verified in
`Papers.arxiv_2602_19989.structureDecomposition_nonempty_witnesses` ($\mathbb{Z}_{29}$ and
$\mathbb{Z}_{131071}$) and `Papers.arxiv_2602_19989.mainTheorems_nonempty_witnesses`
($\{1, 2\}, \{1, 2, 4\} \subseteq \mathbb{Z}_7$).

## Module Structure

### Shared Library Foundations (`PaperLib/`)

- [`PaperLib/Combinatorics/SubsetSequencing/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SubsetSequencing/Basic.lean):
  `Finset.IsOrdering`, partial sums, classical and $t$-weak / strict-$t$-weak sequencing predicates
  in `SubsetSequencing.*` and `Finset.*`, equivalence bridges to
  `PaperLib.GroupTheory.Sequenceable.Subset`, zero-sum valid-ordering equivalence, unit-dilation
  invariance, Graham's conjecture predicates (with bridges from `GrahamPrimeSubsetConjecture`),
  and balanced 4-partition anti-concentration.
- [`PaperLib/Combinatorics/SubsetSequencing/Rectification.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SubsetSequencing/Rectification.lean):
  cube-span cardinality bound `#S ≤ 3 ^ S.addDim`, modular pigeonhole rectification in `ZMod k`
  (including explicit-constant regimes `(2)`, `(3)(a)`, and direct-denominator `(3)(b)`), and
  wraparound-free lifting.
- [`PaperLib/Probability/Combinatorics/LovaszLocalLemma.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/Combinatorics/LovaszLocalLemma.lean):
  event dependency digraphs (`ProbabilityTheory.IsEventDependencyDigraph`) and the symmetric
  Lovász Local Lemma (`symmetric_lovasz_local_lemma_exp_pos`).

### Paper Modules (`Papers/arxiv_2602_19989/`)

- [`Papers/arxiv_2602_19989.lean`](Papers/arxiv_2602_19989/): root umbrella re-exporting all 22 submodules.
- [`Structure.lean`](Papers/arxiv_2602_19989/Structure.lean): modular rectification specializations and structural
  decomposition theorem (`exists_structureDecomposition_sqrt_log`, `exists_structureDecomposition_max`).
- [`Errata.lean`](Papers/arxiv_2602_19989/Errata.lean): formal counterexamples and structural witnesses for the six
  statement discrepancies documented in [Formalization Notes](#formalization-notes).
- [`GreedyWalk.lean`](Papers/arxiv_2602_19989/GreedyWalk.lean): concatenation indexing, `revConcatMid`, and the greedy walk
  avoidance step over $\mathbb{Z}$.
- [`Ordering.lean`](Papers/arxiv_2602_19989/Ordering.lean): coupled two-walk leapfrog ordering over $\mathbb{Z}$ with
  partial-sum distinctness and target-intersection bounds.
- [`BlockOrdering.lean`](Papers/arxiv_2602_19989/BlockOrdering.lean): integer lift and modular projection for `ordering_P_N`,
  `ordering_P_N_int`, and symmetric negative-`δ` reduction `ordering_P_N_neg`.
- [`ZeroBlockOrdering.lean`](Papers/arxiv_2602_19989/ZeroBlockOrdering.lean): `s = 0` ordering construction `ordering_P_N_zero`.
- [`Acceptability.lean`](Papers/arxiv_2602_19989/Acceptability.lean): bounded subset-sum cardinalities, permutation
  anti-concentration, and ≥ `0.99` (and ≥ `0.98` joint `s = 1`) acceptability probability bounds.
- [`Permissibility.lean`](Papers/arxiv_2602_19989/Permissibility.lean): `IsPermissiblePair` and `≥ 1 / 2` fraction bound.
- [`OneShotBlocks.lean`](Papers/arxiv_2602_19989/OneShotBlocks.lean): `Fin (4 * s) ≃ Fin s × Fin 4` block-quarter bijection,
  quarter slices, and `revConcatBlocks`.
- [`OneShotPermUtils.lean`](Papers/arxiv_2602_19989/OneShotPermUtils.lean): permutation fiber anti-concentration, binomial
  bounds, and finite product-of-`uniformOn` identities.
- [`OneShotModel.lean`](Papers/arxiv_2602_19989/OneShotModel.lean): `2 ≤ s` product probability space (`oneShotMeasure`)
  and coordinate independence.
- [`OneShotBlockSets.lean`](Papers/arxiv_2602_19989/OneShotBlockSets.lean): realized quarter sets and modular decoding of
  adjacent permissible pairs.
- [`OneShotBlockSeq.lean`](Papers/arxiv_2602_19989/OneShotBlockSeq.lean): realized block orderings, coordinate-support
  localization, and full sequence ordering.
- [`OneShotIntervalSlicing.lean`](Papers/arxiv_2602_19989/OneShotIntervalSlicing.lean): interval slice decomposition,
  boundary/all-block deterministic exclusions, and Type I / Type II classification.
- [`OneShotSingleModel.lean`](Papers/arxiv_2602_19989/OneShotSingleModel.lean): `s = 1` single-block conditioned probability
  space (`singleMeasure`) and deterministic interval exclusions.
- [`OneShotDeterministic.lean`](Papers/arxiv_2602_19989/OneShotDeterministic.lean) &
  [`OneShotDeterministicUniv.lean`](Papers/arxiv_2602_19989/OneShotDeterministicUniv.lean): deterministic non-vanishing for
  empty and full `bigBlockSet` intervals (`2 ≤ s`).
- [`OneShotDepGraph.lean`](Papers/arxiv_2602_19989/OneShotDepGraph.lean): `blockSigma`-measurability, event dependency
  digraph (`isEventDependencyDigraph_oneShot`), and `24 * t^2 * q + 24 * t^3` out-degree bound.
- [`OneShotTypeII.lean`](Papers/arxiv_2602_19989/OneShotTypeII.lean) & [`OneShotTypeI.lean`](Papers/arxiv_2602_19989/OneShotTypeI.lean):
  individual Type II and Type I bad-event probability upper bounds.
- [`OneShotControl.lean`](Papers/arxiv_2602_19989/OneShotControl.lean): `exists_ordered_P_N_of_structure`,
  `oneShot_exists_weakSequencing`, `lem_oneshot`, and `oneShot_exists_sequencing`.
- [`MainTheorems.lean`](Papers/arxiv_2602_19989/MainTheorems.lean): `thm_main2`, `thm_mainClassic`, `thm_mainBK`,
  `partial_grahamConjecture_of_le_exp_cbrt`, and `mainTheorems_nonempty_witnesses`.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2602_19989'
lake exe axioms --module 'Papers.arxiv_2602_19989'
```

## Formalization Notes

This file documents minor statement discrepancies encountered when formalizing Simone Costa and
Stefano Della Fiore, *"New bounds for (weak) sequenceability in $\mathbb{Z}_k$"*
(`arXiv:2602.19989v1`, compiled source `new.tex`),
together with formal counterexamples and witnesses proved in
[`Errata.lean`](Papers/arxiv_2602_19989/Errata.lean) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) and the repairs applied across the formalization.

All six discrepancies are minor and local: once clarified, every downstream theorem in the paper
(`thm:main2`, `thm:mainClassic`, `thm:mainBK`, `lem:oneshot`, `lemm:permissible`, `prop:ordering-P-N`,
and `prop:structure`) holds unconditionally in full generality.

---

### 1. Strict vs. Proper-Prefix $t$-Weak Sequenceability (`new.tex:120-122`)

- **Compiled text**: Section 1 (`new.tex:120-122`) defines a $t$-weak sequencing by requiring that
  *"for every $i \neq j$ with $1 \le |i - j| \le t$, the partial sums $p_i$ and $p_j$ are non-zero
  and distinct"*. In particular, taking $(i, j) = (|A| - 1, |A|)$ forces the *final* partial sum
  $p_{|A|} = \sum_{x \in A} x$ to be nonzero whenever $|A| \ge 2$ and $t \ge 1$.
- **Discrepancy**: For every odd prime $p$, the set $A = \mathbb{Z}_p \setminus \{0\}$ has size
  $p - 1 \ge 2$ and total sum $\sum_{x \in A} x = 0$, so $p_{|A|} = 0$ in every ordering of $A$,
  meaning $A$ fails the literal strict definition even at $t = 1$. Choosing $p$ sufficiently large
  gives $1 \le \exp(c (\log p)^{1/4})$ for any $c > 0$, so Theorem `\label{thm:main2}`
  (`new.tex:174-180`) cannot hold under the literal strict phrasing.
- **Formal counterexample (`Papers.arxiv_2602_19989.literal_strict_weak_main_theorem_counterexample`)**:
  Proves for every $c > 0$ the existence of a prime $p$ (`p.minFac = p`) and $A = \mathbb{Z}_p
  \setminus \{0\}$ with $1 \le \exp(c (\log p)^{1/4})$ and `¬ A.IsStrictWeakSequenceable 1`
  (while `Papers.arxiv_2602_19989.weak_sequenceable_one_of_not_mem_zero` proves `A.IsWeakSequenceable 1`
  for every $0 \notin A$).
- **Resolution**: Consistent with the proof in Section 2.3 (`new.tex:392`, `new.tex:460`), which
  explicitly equates $t$-weak sequenceability with nonvanishing of proper nonempty intervals of
  length at most $t$, the formalization uses the proper-prefix convention (`Finset.IsWeakSequenceable`,
  restricting $p_i \neq 0$ to proper prefixes $1 \le i \le |A| - 1$), under which
  `Papers.arxiv_2602_19989.thm_main2` and `Papers.arxiv_2602_19989.lem_oneshot` hold in full.

---

### 2. Ordering $P$ and $N$, Missing Hypothesis $\delta \notin -N$, and Sign of $\delta$ (`new.tex:247`, `new.tex:262-272`)

- **Compiled text**:
  1. Proposition `\label{prop:ordering-P-N}` (`new.tex:262-272`) assumes $P \subseteq (0, \frac{k}{4|P \cup N|})$,
     $N \subseteq (-\frac{k}{4|P \cup N|}, 0)$, $\delta \in (0, \frac{k}{4|P \cup N|})$, and
     $\delta \neq -\sum_{n \in N} n$ when $P \neq \emptyset$, without explicitly assuming $\delta \notin -N$.
  2. The Structure Theorem (`\label{prop:structure}`, `new.tex:247`) only guarantees
     $\delta \in (-k/4, k/4)$ (allowing $\delta < 0$, and not necessarily restricting $|\delta| < \frac{k}{4|P \cup N|}$),
     whereas `\label{prop:ordering-P-N}` (`new.tex:263`) states $\delta > 0$.
- **Discrepancy**:
  1. When $\delta \in -N$, placing $\delta$ immediately before $\mathbf{n}$ risks creating a collision
     with $-\delta \in N$ or hitting $0$ after summing $\overline{\mathbf{p}}, \delta$ and an initial
     prefix of $\mathbf{n}$. In $\mathbb{Z}_{100}$ with $P = \{1\}$, $N = \{-2, -3\}$, and $\delta = 2$,
     every stated hypothesis of `\label{prop:ordering-P-N}` holds (including $P \neq \emptyset$ and
     $\delta \neq 5 = -\sum_{n \in N} n$), yet both $(1, 2, -2, -3)$ and $(1, 2, -3, -2)$ fail:
     $(1, 2, -2)$ repeats partial sum $1$, and $(1, 2, -3)$ hits proper prefix sum $0$.
  2. In $\mathbb{Z}_{100}$ with $P = \{1\}$, $N = \{-2\}$, and $\delta = -2 \in (-100/4, 0)$, all
     conditions of `\label{prop:structure}` hold with $\delta < 0$, so invoking `\label{prop:ordering-P-N}`
     requires handling $\delta < 0$ symmetrically.
- **Formal counterexamples & witnesses**:
  - `Papers.arxiv_2602_19989.literal_ordering_proposition_counterexample` and
    `Papers.arxiv_2602_19989.exists_ordering_proposition_counterexample` refute the literal
    statement of `\label{prop:ordering-P-N}` in $\mathbb{Z}_{100}$ when $-\delta \in N$.
  - `Papers.arxiv_2602_19989.structure_negative_delta_witness` exhibits a valid Structure Theorem
    configuration with $\delta = -2 < 0$ and the reversed-negated partial-sum sequencing $(1, -2, -2)$.
- **Resolution**:
  - `Papers.arxiv_2602_19989.ordering_P_N` and `Papers.arxiv_2602_19989.ordering_P_N_int` include
    the missing hypothesis `-δ ∉ N` (supplied by `\label{prop:structure}` item (iii), `new.tex:252`)
    and relax `δ.valMinAbs < k / (4 * |P ∪ N|)` to `δ.valMinAbs < k / 4`.
  - `Papers.arxiv_2602_19989.ordering_P_N_neg` establishes the symmetric negative-$\delta$ case
    via negation and reversal (`-N`, `-P`, `-δ`), and
    `Papers.arxiv_2602_19989.exists_ordered_P_N_of_structure` unifies both signs.

---

### 3. Prefix vs. Suffix Acceptability for $\mathbf{t}_u$ and Adjacent Permissibility (`new.tex:319`, `new.tex:322-323`, `new.tex:343`)

- **Compiled text**: Section 2.3 (`new.tex:322`) defines an ordering $t_1, \dots, t_{|T_u|}$ of the
  final quarter block $T_u$ to be acceptable if its *prefix* sums $t_1 + \dots + t_k$ ($1 \le k \le K$)
  avoid $-\mathrm{IS}(\mathbf{n}) \cup (\delta + \mathrm{IS}(\mathbf{p}))$. Likewise, `new.tex:343`
  states adjacent permissibility without explicitly reversing the left block or distinguishing prefix
  avoidance when $T_u$ meets $\mathbf{n}$.
- **Discrepancy**: In the concatenated sequence $\overline{\mathbf{p}}, \mathbf{t}_1, \dots, \mathbf{t}_u, \mathbf{n}$
  (`new.tex:376`), $\mathbf{t}_u$ immediately precedes $\mathbf{n}$ (and, taking complements across the
  total sum $\sum_{x \in A'} x = \sum \mathbf{p} + \delta + \sum \mathbf{n}$, intervals spanning
  $\overline{\mathbf{p}}, \mathbf{t}_1, \dots, \mathbf{t}_u$ with suffix in $\mathbf{t}_u$ also reduce
  to suffix sums of $\mathbf{t}_u$). A literal *prefix* constraint on $\mathbf{t}_u$ fails to prevent
  zero-sum boundary intervals starting in the last $K$ elements of $\mathbf{t}_u$ and entering $\mathbf{n}$.
  Concretely, in $\mathbb{Z}_{101}$ with $D_s = \{1, 2, 4, 8\}$, $T_u = \{1, 2\}$, $K = 2$,
  $\delta = 5$, and $\mathbf{n} = (-2, -10)$, the ordering $\mathbf{t}_u = (1, 2)$ satisfies the
  literal prefix condition against $-\mathrm{IS}(\mathbf{n}) \cup \{\delta\} = \{0, 2, 12, 5\}$, yet
  has adjacent zero-sum pair $2 + (-2) = 0$. Conversely, $\mathbf{t}'_u = (2, 1)$ satisfies the
  *suffix* acceptability condition (prefix sums of $\overline{\mathbf{t}'_u}$) and avoids zero
  across the boundary.
- **Formal counterexample (`Papers.arxiv_2602_19989.literal_terminal_block_acceptability_counterexample`)**:
  Explicitly certifies both the literal prefix failure for $\mathbf{t}_u = (1, 2)$ and the suffix
  success for $\mathbf{t}'_u = (2, 1)$ in $\mathbb{Z}_{101}$.
- **Resolution**: `IsAcceptableTail` in [`Acceptability.lean`](Papers/arxiv_2602_19989/Acceptability.lean) is imposed on the
  reversed terminal fourth quarter `bt_{4s-1} ∘ Fin.rev`, and `IsPermissiblePair` in
  [`Permissibility.lean`](Papers/arxiv_2602_19989/Permissibility.lean) reverses the left block ordering `t_A ∘ Fin.rev`
  (matching `new.tex:412`), propagated across `OneShotModel`, `OneShotSingleModel`,
  `OneShotDeterministic`, `OneShotDeterministicUniv`, `OneShotTypeI`, `OneShotTypeII`, and
  `OneShotControl`.

---

### 4. Explicit Small-Prime Threshold $p \ge p_0$ in the Structure Theorem (`new.tex:237-256`)

- **Compiled text**: Theorem `\label{prop:structure}` (`new.tex:237-256`) states that *for every
  nonempty subset $A \subseteq \mathbb{Z}_k \setminus \{0\}$* there exists a dilation $\lambda \in
  \mathbb{Z}_k^\times$ admitting the partition $\lambda \cdot A = P \cup N \cup \bigcup_{j=1}^s D_j$
  with the stated properties.
- **Discrepancy**: The proof requires the least prime divisor $p = k.\mathrm{minFac}$ to satisfy a
  sufficiently large absolute lower bound $p \ge p_0$. For $k = 3$ ($p = 3$) and $A = \{1\} \subseteq
  \mathbb{Z}_3 \setminus \{0\}$, any partition requires $P \subseteq (0, 3 / (4 |P \cup N|))$ and
  $N \subseteq (-3 / (4 |P \cup N|), 0)$, forcing $P = N = \emptyset$ whenever $P \cup N \neq \emptyset$.
  This contradicts both $\lambda \cdot A = P \cup N$ when $s = 0$ and $(P \cup N) \neq \emptyset$
  when $s > 0$.
- **Formal counterexample (`Papers.arxiv_2602_19989.literal_structure_small_modulus_counterexample`)**:
  Proves `¬ StructureDecomposition 3 {1} R u P N s D` for all `R`, `u`, `P`, `N`, `s`, `D`.
- **Resolution**: `exists_structureDecomposition_sqrt_log` and `exists_structureDecomposition_max`
  in [`Structure.lean`](Papers/arxiv_2602_19989/Structure.lean) include the explicit threshold `p₀ ≤ k.minFac`. In the
  main theorems (`thm_main2`, `thm_mainClassic`, `thm_mainBK`, `partial_grahamConjecture_of_le_exp_cbrt`
  in [`MainTheorems.lean`](Papers/arxiv_2602_19989/MainTheorems.lean)), shrinking the constant `c > 0` forces `t ≤ 1` or
  `#A ≤ 1` whenever `k.minFac < p_bar` (as observed in `new.tex:459-460, 496-497`), so the main
  theorems require no lower bound on `k` or `k.minFac`.

---

### 5. Zero-Degree Boundary in the Symmetric Lovász Local Lemma (`new.tex:348-353`)

- **Compiled text**: Lemma `\label{lem:LLL}` (`new.tex:348-353`) states the symmetric Lovász Local
  Lemma hypothesis as $e P D \le 1$, where each event $E_i$ is mutually independent of all others
  except for at most $D$ events.
- **Discrepancy**: At $D = 0$, $m = 1$, $P = 1$, and $E_1 = \Omega$ (a single sure event with
  dependency degree $0$), $e P D = 0 \le 1$ holds trivially while $\mathbb{P}(\overline{E_1}) = 0$.
  The standard Erdős–Lovász condition is $e P (D + 1) \le 1$ (or $P (D + 1) \le e^{-1}$), which is
  also strictly needed in the proof of `\label{lem:oneshot}` (`new.tex:436-442`) and holds with room
  to spare once $P \le \exp(-\Theta(K \log R))$ and $D = O(t^2 R + t^3)$.
- **Formal counterexample (`Papers.arxiv_2602_19989.literal_symmetric_lll_zero_degree_counterexample`)**:
  Constructs the $D = 0$, $m = 1$, $P = 1$ counterexample on the fair-coin probability space
  `Fin 1 → Bool`.
- **Resolution**: [`OneShotControl.lean`](Papers/arxiv_2602_19989/OneShotControl.lean) applies
  `ProbabilityTheory.symmetric_lovasz_local_lemma_exp_pos` with the sharp criterion
  `Real.exp 1 * P * (d + 1) ≤ 1` (`d + 1` proved via `lll_critical_bound`).

---

### 6. Missing $Y_j^\pm$-Avoidance Bounds on $(\mathbf{p}, \mathbf{n})$ in the One-Shot Lemma (`new.tex:358-413`)

- **Compiled text**: Lemma `\label{lem:oneshot}` (`new.tex:358-395`) assumes that $A' = P \cup N \cup \bigcup_{\ell=1}^s D_\ell$
  is a union of disjoint subsets with $D_1, \dots, D_s$ dissociated of size $m \equiv 0 \pmod 4$,
  $D_1 \cup D_s \cup \{\delta\}$ dissociated (when $s \ge 2$), and fixed sequences $\mathbf{p}$ of
  $P$ and $\mathbf{n}$ of $N$ whose concatenation $\overline{\mathbf{p}}, \delta, \mathbf{n}$ is a
  $t$-weak sequencing (only mentioning the Proposition 2.3 $Y_j^\pm$-avoidance bounds later inside
  the proof at `new.tex:408-409`).
- **Discrepancy**: Without requiring $(\mathbf{p}, \mathbf{n})$ to satisfy the Proposition 2.3
  intersection bounds against $Y_j^+ = -(\text{j-sums of } D_1) \cup (-\delta + \text{j-sums of } D_s)$
  and $Y_j^- = -(\text{j-sums of } D_s) \cup (-\delta + \text{j-sums of } D_1)$, no acceptable
  ordering of $T_1$ (or $T_u$) need exist, rendering the conditional probability distribution empty.
  In $\mathbb{Z}_{1000003}$ with $D_0 = \{1, 2, 4, 8\}$, $D_1 = \{16, 32, 64, 128\}$,
  $D_2 = \{256, 512, 1024, 2048\}$ ($\delta = 4095$), $\mathbf{p} = (-1, -10, 9, -2, 100, -104)$, and
  $\mathbf{n} = (1000)$, all stated hypotheses of `\label{lem:oneshot}` hold (including
  `AddDissociated (D_0 ∪ D_2 ∪ {δ})` and full partial-sum sequenceability of `revConcatMid p δ n`),
  yet $-D_0 = \{-1, -2, -4, -8\} \subseteq \mathrm{IS}(\mathbf{p})$, so *every* ordering of any
  subset of $D_0$ fails length-$1$ head acceptability (`k = 0`).
- **Formal counterexample (`Papers.arxiv_2602_19989.literal_oneshot_without_avoidance_counterexample`)**:
  Certifies all hypotheses of `\label{lem:oneshot}` in $\mathbb{Z}_{1000003}$ while proving that
  every `bt : Fin 1 → ZMod 1000003` with entries in `D 0` hits `Y_p 0` at index `0`.
- **Resolution**: `Papers.arxiv_2602_19989.lem_oneshot` in [`OneShotControl.lean`](Papers/arxiv_2602_19989/OneShotControl.lean)
  explicitly includes the Proposition 2.3 avoidance bounds `hp_bnd` and `hn_bnd` on `(p, n)` and
  establishes parts (1)–(3) for both `s = 1` and `2 ≤ s`; downstream `oneShot_exists_weakSequencing`
  and `oneShot_exists_sequencing` obtain `(p, n)` satisfying `hp_bnd` and `hn_bnd` from
  `exists_ordered_P_N_of_structure`.
