# Formalization of *Two Efficient Message-passing Exclusive Scan Algorithms*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jesper Larsson Träff, *"Two Efficient Message-passing Exclusive
Scan Algorithms"* (`arXiv:2604.25667`), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Two Efficient Message-passing Exclusive Scan Algorithms*
- **Author(s)**: Jesper Larsson Träff
- **Copyright**: Copyright © 2026 Jesper Larsson Träff (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25667 (`arXiv:2604.25667v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all theoretical results of `arXiv:2604.25667` (Sections 1–3) over an
arbitrary associative binary operator `[Semigroup α]` (requiring neither commutativity, nor an
identity element, nor inverses; element-wise vector reduction `Fin m → α` is covered directly via
`Pi.instSemigroup` and `exclusiveScan_pi` / `inclusiveScan_pi`):

1. **One-ported synchronous message-passing model & lower bounds** (`Defs.lean`, `LowerBound.lean`):
   - Exact one-ported send-receive topologies (`OnePortTopology`, `circulantTopology`) and
     synchronous round execution (`execOnePortRound`, `execRounds`) tracking both local buffers
     and exact per-processor operator application counts.
   - General causal-cone bound `causalKnowledge_card_le` (`≤ 2^k` after `k` rounds) and
     information-theoretic round lower bounds `inclusiveScan_round_lower_bound` (`⌈log₂ p⌉`) and
     `exclusiveScan_round_lower_bound` (`⌈log₂(p - 1)⌉`).
   - Baseline straight doubling inclusive scan (`straightDoubling_correct`).
2. **Algorithm 1 (`alg:exscan`), Proposition 1 (`thm:exscan`), and Corollary 1 (`cor:bestq`)**
   (`QDoubling.lean`):
   - Exact modeling of the `q'`-doubling hybrid exclusive scan algorithm (`alg1Specs`, `alg1Run`)
     with Round 0, Phase 1 (`while s < 2^{q'}`), skip adjustment `s ← s - 1`, and Phase 2
     (`while s < p - 1`).
   - Full proof of Proposition 1 (`proposition_1`): correctness, exact real-logarithm round count
     `q = ⌈log₂(p - 1) + log₂(2^{q'} / (2^{q'} - 1))⌉ = ⌈log₂((2^{q'} / (2^{q'} - 1)) * (p - 1))⌉`,
     and `≤ q + q' - 2` operator applications per processor.
   - Special cases `oneDoubling_correct` (`q' = 1`) and `twoOpDoubling_correct` (`q' = ⌈log₂ p⌉`).
   - Full proof of Corollary 1 (`corollary_1`): exact real-logarithm and power-of-two
     characterizations for achieving `q = ⌈log₂ p⌉` rounds, and minimality of
     `bestQ' p = q - ⌊log₂(2^q - p + 1)⌋ = ⌈q - log₂(2^q - p + 1)⌉₊`.
3. **Algorithm 2 (`alg:adjustedexscan`) and Proposition 2 (`thm:exscanadjusted`)**
   (`RoughlyHalving.lean`):
   - Backward-recursive roughly halving skips `halvingSkip p k` (`s_q = p`, `s_k = ⌈s_{k+1} / 2⌉`),
     bit-shift closed form `halvingSkip_eq_shiftRight` (`s_k = ((p - 1) >>> (q - k)) + 1`), parity
     recurrences, and even-skip popcount identity `card_even_halvingSkip`.
   - Full proof of Proposition 2 (`proposition_2` for `p ≥ 3`, and `alg2Run_correct_all` for all
     `p ≥ 1`): correctness in `⌈log₂ p⌉` communication rounds with at most
     `⌈log₂ p⌉ + popcnt(p - 1) - 2 - even(p)` operator applications per processor for `p ≥ 3`
     (and `0` applications for `p ∈ {1, 2}`).
4. **Concrete witnesses** (`Witnesses.lean`):
   - Unconditional witnesses on 3-element vectors over the non-commutative, non-invertible
     `FreeSemigroup ℕ` (verifying Table 1 parameter values at `p = 24, 32, 33`) and protocol
     embeddings showing tightness/inhabitation of both communication lower bounds.

Appendix A (`sec:evaluation`, `main.tex:865-1165`) reports empirical MPI cluster running-time
benchmarks rather than mathematical theorems and is outside the scope of formal proof.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_25667.lean` | Public umbrella re-exporting all submodules |
| `Papers/arxiv_2604_25667/Defs.lean` | Semigroup range products, scan specs, one-ported model, `popcnt` |
| `Papers/arxiv_2604_25667/LowerBound.lean` | Causal-cone bound, scan round lower bounds, straight doubling scan |
| `Papers/arxiv_2604_25667/QDoubling.lean` | Algorithm 1 (`alg:exscan`), Proposition 1, special cases, Corollary 1 |
| `Papers/arxiv_2604_25667/RoughlyHalving.lean` | Roughly halving skips, Algorithm 2 (`alg:adjustedexscan`), Proposition 2 |
| `Papers/arxiv_2604_25667/Witnesses.lean` | Non-commutative vector witnesses and lower-bound tightness witnesses |

## Theorem Correspondence

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2604_25667`) |
| :--- | :--- |
| Inclusive / exclusive scan (`main.tex:146-154`) | `inclusiveScan`, `exclusiveScan`, `inclusiveScan_pi`, `exclusiveScan_pi` |
| Round lower bounds (`main.tex:184-188, 203-205`) | `causalKnowledge_card_le`, `inclusiveScan_round_lower_bound`, `exclusiveScan_round_lower_bound` |
| Straight doubling inclusive scan (`main.tex:319-338`) | `straightDoublingSpecs`, `straightDoublingRun`, `straightDoubling_correct` |
| Algorithm 1 (`alg:exscan`, `main.tex:253-308`) | `alg1Specs`, `alg1Rounds`, `alg1Run` |
| Proposition 1 (`thm:exscan`, `main.tex:418-426`) | `proposition_1`, `alg1Rounds_eq_ceil_logb`, `alg1LogExpr_eq` |
| `1`-doubling / two-`⊕` doubling (`main.tex:340-385`) | `oneDoubling_correct`, `twoOpDoubling_correct` |
| Corollary 1 (`cor:bestq`, `main.tex:460-475`) | `bestQ'`, `bestQ'_bounds`, `alg1Rounds_eq_clog_iff_nat`, `corollary_1` |
| Roughly halving skips (`main.tex:720-754`) | `halvingSkip`, `halvingSkip_eq_shiftRight`, `halvingSkip_succ_of_odd`, `halvingSkip_succ_of_even`, `card_even_halvingSkip` |
| Algorithm 2 (`alg:adjustedexscan`, `main.tex:756-805`) | `alg2RoundSpec`, `alg2Specs`, `alg2Run` |
| Proposition 2 (`thm:exscanadjusted`, `main.tex:807-815`) | `proposition_2`, `alg2Run_correct_all`, `proposition_2_opBound_nonneg` |

## Formalization Notes

1. **Boundary cases `p ∈ {1, 2}` in Proposition 2 (`thm:exscanadjusted`, `main.tex:807-815`, `arXiv:2604.25667`)**:
   Proposition 2 states an operator-application upper bound of
   `q + popcnt(p - 1) - 2 - even(p)` without explicitly restricting `p ≥ 3`. For `p = 2`
   (`q = 1`, `popcnt(1) = 1`, `even(2) = 1`) and `p = 1` (`q = 0`, `popcnt(0) = 0`,
   `even(1) = 0`), the loop `for k = 1, ..., q - 1` is empty, so Algorithm 2 performs `0`
   applications of `⊕`, while the literal integer expression evaluates to `-1` (at `p = 2`) and
   `-2` (at `p = 1`), strictly below `0`. This is verified in
   `Papers.arxiv_2604_25667.proposition_2_opBound_counterexample_p2` and
   `Papers.arxiv_2604_25667.proposition_2_opBound_counterexample_p1`. For all `p ≥ 3`, the
   stated formula is nonnegative (`proposition_2_opBound_nonneg`) and holds unconditionally
   (`proposition_2`), while `alg2Run_correct_all` covers all `p ≥ 1` uniformly.
2. **Best threshold `p'` in Algorithm 1 caption and prose (`main.tex:262, 479`, `arXiv:2604.25667`)**:
   The caption of Algorithm 1 and the paragraph following Corollary 1 state that the best threshold
   is `p' = 2^{⌈log₂ p⌉} - p + 1`, whereas the proof of Corollary 1 (`main.tex:472`) derives
   `2^{q'} ≥ 2^q / (2^q - p + 1)`, so the corresponding threshold is `p' = 2^{q'}` with
   `q' = ⌈q - log₂(2^q - p + 1)⌉ = q - ⌊log₂(2^q - p + 1)⌋`. As verified in
   `Papers.arxiv_2604_25667.bestP'_prose_formula_counterexample`, at `p = 32` (`q = 5`),
   `2^q - p + 1 = 1` yields `0` Phase-1 iterations (`q' = 1`) and `6 > 5` total rounds, whereas
   `p' = 2^{bestQ' 32} = 32` achieves `5` rounds.
3. **Minor notation slips in prose (`arXiv:2604.25667`)**:
   - In the Introduction (`main.tex:225`) and Summary (`main.tex:846`), the operator count of
     Algorithm 1 is written `q - q' - 2`, whereas the Abstract (`main.tex:107`), Proposition 1
     (`main.tex:424`), and its proof (`main.tex:453`) state and prove `q + q' - 2` (formalized in
     `proposition_1`).
   - In the proof of Proposition 2 (`main.tex:828-829`), the index range for even skips is written
     `k = 2, ..., q - 1`; the `for k = 1, ..., q - 1` loop inspects `s_{k+1}` over
     `k + 1 ∈ {2, ..., q}` (formalized in `card_even_halvingSkip`).
   - In the caption of Algorithm 1 (`main.tex:260`), the Phase-2 termination condition is written
     `s < p`, whereas the pseudocode (`main.tex:293`) and Proposition 1 proof (`main.tex:440`) use
     `s < p - 1` (formalized in `alg1Phase2Specs`).
