# Toward Optimality: A Tighter Analysis of Message Complexity for Leader Election in Diameter-Two Networks (`arXiv:2604.18029`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Toward Optimality: A Tighter Analysis of Message Complexity for Leader Election in Diameter-Two Networks* by Abhijit Sadhukhan, Adri Bhattacharya, and Anisur Rahaman Molla (`arXiv:2604.18029`). Every compiled definition, lemma, and theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Toward Optimality: A Tighter Analysis of Message Complexity for Leader Election in Diameter-Two Networks*
- **Author(s)**: Abhijit Sadhukhan, Adri Bhattacharya, Anisur Rahaman Molla
- **Copyright**: Copyright © 2026 Abhijit Sadhukhan, Adri Bhattacharya, Anisur Rahaman Molla (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18029 (`arXiv:2604.18029v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2604_18029` and are re-exported by `Papers/arxiv_2604_18029.lean`:

- **`Papers/arxiv_2604_18029/Model.lean`**:
  - Diameter-two graph properties (`connected_of_diam_eq_two`, `three_le_card_of_diam_eq_two`, `degree_pos_of_diam_eq_two`, `edge_bounds_of_diam_eq_two`) built directly on Mathlib's `SimpleGraph` and `SimpleGraph.diam`.
  - Definition 1 (`LeaderStatus`, `SolvesLeaderElectionIn`), bridged to `Cslib.Distributed.LocalGraph.ElectsUniqueLeader` (`solvesLeaderElectionIn_imp_electsUniqueLeader`).
  - Synchronous point-to-point CONGEST execution (`PointToPointProtocol`, `leaderElectionProtocol`) faithfully implementing all steps of Algorithm 1, together with exact round-by-round message counting (`leaderElectionProtocol_totalMessages`), deterministic 2-round correctness (`leaderElectionProtocol_solves_iff`), and the independent Bernoulli candidate distribution (`candidatePMF`) constructed from `Cslib.Probability.PMF.pi` and `Cslib.Probability.PMF.coin`.
- **`Papers/arxiv_2604_18029/MessageComplexity.lean`**:
  - Expected total messages `𝔼[M^{entire}] = 2 ∑ v, (1 + log₂ d_v) ≤ 2 n (1 + log₂ n)` (`expectedTotalMessages_eq_of_degree_pos`, `expectedTotalMessages_le_of_diam_eq_two`).
  - Degree bucketing `V_i = {v | 2^{i-1} ≤ d_v < 2^i}` with `k = ⌊log₂ n⌋ + 1` (`bucketCount_spec`, `sum_bucketSize_eq_card`, `sum_bucketMessages_eq_totalMessages`) and Lemma 1 (`lemma_bound_of_Yi`).
  - Multiplicative Chernoff bound `Pr[Y ≥ R] ≤ 2^{-R}` for `R ≥ 6 𝔼[Y]` (`chernoff_six_mean`), derived directly from `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log`.
  - Case I–III bounds (`case_one_bucketMessages_le`, `case_two_single_bucket_prob`, `case_two_sum_prob`, `case_three_single_bucket_prob`, `case_three_sum_prob`) and Theorem 2 (`totalMessages_tail_explicit`, `totalMessages_tail_all_diam_two`, `totalMessages_tail_85`, `message_complexity_whp`).
  - High-probability correctness (`prob_no_candidate_le`) and Theorem 1 (`main_theorem_explicit`, `main_theorem_85`, `main_theorem`).
- **`Papers/arxiv_2604_18029/Witnesses.lean`**:
  - Concrete family of diameter-two star graphs `starGraph n` (`K_{1, n - 1}`) for all `n ≥ 3` (`starGraph_diam_eq_two`, `nonvacuity_diam_two_arbitrary_size`), including a direct instantiation of `main_theorem_85` at `n = 2 ^ 38` (`nonvacuity_main_theorem_85`).
  - Concrete non-star diameter-two graph `kFiveMinusEdge` (`K₅ - e`), concrete 2-round execution of Algorithm 1 (`kFiveMinusEdge_algorithm_execution`), and a counterexample to the intermediate inequality at `main.tex:657` (`kFiveMinusEdge_intermediate_bound_counterexample`).

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2604_18029` |
| :--- | :--- |
| Edge bounds `n - 1 ≤ m < n(n - 1)/2` (`main.tex:345`) | `edge_bounds_of_diam_eq_two` |
| Definition 1: Leader Election (`def:le`, `main.tex:346-350`) | `LeaderStatus`, `SolvesLeaderElectionIn`, `solvesLeaderElectionIn_imp_electsUniqueLeader` |
| Algorithm 1: Randomized Leader Election (`alg:degree_based_leader_election`, `main.tex:386-409`) | `PointToPointProtocol`, `leaderElectionProtocol`, `candidateProb`, `candidatePMF`, `leaderElectionProtocol_totalMessages`, `leaderElectionProtocol_solves_iff` |
| Expectation bound `𝔼[M^{entire}] ≤ 2 n (1 + log₂ n)` (`main.tex:447-477`) | `expectedTotalMessages_eq_of_degree_pos`, `expectedTotalMessages_le_of_diam_eq_two` |
| Lemma 1: `𝔼[Y_i] ≤ 3 i n_i / 2^i` for `i ≥ 2` (`bound of Y_i`, `main.tex:495-526`) | `lemma_bound_of_Yi` |
| Theorem 2: `Pr[M^{entire} ≥ O(n log n)] ≤ 1 / n^4` (`main.tex:545-747`) | `chernoff_six_mean`, `case_one_bucketMessages_le`, `case_two_sum_prob`, `case_three_sum_prob`, `totalMessages_tail_explicit`, `totalMessages_tail_85`, `totalMessages_tail_all_diam_two`, `message_complexity_whp` |
| Theorem 1: `O(1)` rounds, `O(n log n)` messages w.h.p. (`main:theorem`, `main.tex:415-417`) | `prob_no_candidate_le`, `main_theorem_explicit`, `main_theorem_85`, `main_theorem` |

## Formalization Notes

1. **Logarithm base and candidate-charged message accounting**: Throughout `main.tex`, `log` denotes the base-2 logarithm `log₂` (`Real.logb 2`), as fixed by `log(2^i) = i` (`main.tex:509`) and `2^{-6 log n} = 1 / n^6` (`main.tex:620-621`). Under `d_v ≥ 1`, `p_v = (1 + log₂ d_v) / d_v ∈ (0, 1]` holds for all positive integer degrees without truncation (`candidateProb_nonneg`, `candidateProb_le_one`). In `main.tex:444-452`, `M_v = 2 d_v X_v` charges to each candidate `v` the `d_v` messages it sends in Round 1 and the `d_v` referee replies it receives in Round 2; `leaderElectionProtocol_totalMessages` verifies that `∑ v, M_v` equals the exact total number of directed messages transmitted across all edges in the 2-round execution.
2. **Intermediate bucket-index bound in Case II (`main.tex:655-666`) and bucket-count convention (`main.tex:487, 710`)**:
   - In Case II (`main.tex:657`), the proof writes `∑_{i ∈ ℐ} i n_i ≤ ∑_{i=2}^k i n_i ≤ n log₂ n` by bounding `i ≤ log₂ n`. However, under the bucket count `2^{k-1} ≤ n < 2^k` (`main.tex:487`), the top bucket index is `k = ⌊log₂ n⌋ + 1`, which satisfies `k ≤ log₂ n + 1` and exceeds `log₂ n` whenever `n` is not a power of two (and similarly for `2^{k-1} < n ≤ 2^k`). On the concrete diameter-two graph `K₅ - e` (`n = 5`, `k = 3`, degrees `3, 3, 4, 4, 4`, so `n₂ = 2` and `n₃ = 3`), `kFiveMinusEdge_intermediate_bound_counterexample` proves `5 log₂ 5 < 13 = ∑_{i=2}^3 i n_i`.
   - Using the exact bound `i ≤ log₂ n + 1` yields `Pr[M' ≥ 36 n (log₂ n + 1)] ≤ 1 / n^5` (`case_two_sum_prob`) and combined bound `Pr[M^{entire} ≥ 84 n log₂ n + 38 n] ≤ 2 / n^5` (`totalMessages_tail_explicit`). Because the paper's final threshold `85 n log₂ n` (`main.tex:736`) leaves `1 · n log₂ n` of slack above `84 n log₂ n`, the extra linear term `38 n` is absorbed for all `n ≥ 2 ^ 38`, so the exact headline constant `85 n log₂ n` holds (`totalMessages_tail_85`), and `122 n log₂ n` holds uniformly for all diameter-two graphs `n ≥ 3` (`totalMessages_tail_all_diam_two`).
   - Consistently using `2^{k-1} ≤ n < 2^k` (`main.tex:487`) throughout Case III (rather than the swapped strictness `2^{k-1} < n ≤ 2^k` at `main.tex:710`) still directly yields `∑_{i=1}^k 2^{i+1} ≤ 2^{k+2} = 8 · 2^{k-1} ≤ 8 n`.
   - The Chernoff bound cited at `main.tex:605` as `[Theorem 4.4(3)]{lynch1996distributed14}` (standard Mitzenmacher–Upfal Theorem 4.4(3)) is proved unconditionally from `Cslib.Probability.PMF.pi_sum_ge_one_add_mul_le_exp_log` (`chernoff_six_mean`).
3. **Self-contained proof of high-probability correctness**: While `main.tex:412-413` cites Chatterjee et al. (Distributed Computing, 2020, Lemma 3) for the `O(1)`-round high-probability correctness of Algorithm 1, this formalization proves both exact 2-round deterministic correctness whenever at least one candidate is elected (`leaderElectionProtocol_solves_iff`) and the failure bound `Pr[no candidate] ≤ 1 / (e · n)` (`prob_no_candidate_le`) directly under standard Lean axioms, yielding Theorem 1 (`main_theorem`, `main_theorem_explicit`, `main_theorem_85`) with high-probability exponent `c = 1 ≥ 1` matching Footnote 1 (`main.tex:311`).
