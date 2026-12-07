# Metric Dimensions of March Madness Brackets (`arXiv:2602.06950`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sam Spiro, *Metric Dimensions of March Madness Brackets* (`arXiv:2602.06950`,
2026-02-06). All proofs compile with zero `sorry`s **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero external axioms. Every sound definition, construction,
lemma, proposition, theorem, corollary, figure, and Section 6 probability bound of the paper is
formalized inside `Papers.arxiv_2602_06950`, together with a formal disproof and `q_min`
repair of the literal `q_max` resolving-number upper bound in Theorems 4 and 9 (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Metric Dimensions of March Madness Brackets*
- **Author(s)**: Sam Spiro
- **Copyright**: Copyright © 2026 Sam Spiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06950 (`arXiv:2602.06950v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

- In Section 6 (Problem 1, `Brackets.tex:864–868`), the uniform standard-tournament resolution bound
  `Pr[ℬ σ-resolves R] ≤ 1 - (1 - 2t / n)^2 = 4t / n - 4t^2 / n^2` holds for `t ≤ n / 2` (matching
  `Brackets.tex:868`), is tight at `t = n / 2`, and fails above `n / 2` (witnessed on `n = 4, t = 3`
  by `Papers.arxiv_2602_06950.exists_resolvedBracketProb_gt_one_sub_sq_above_half`).

## Module Inventory

Root export: [`Papers/arxiv_2602_06950.lean`](Papers/arxiv_2602_06950/)

| Module | Source Coverage (`Brackets.tex`) | Key Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2602_06950/Basic.lean) | Def. 1 (`L151–159`), Anti-arborescence (`L201`), Def. 2 (`L205–212`), Def. 5 (`L257–259`), Lemmas 3.1–3.2, Prop. 3.3 | `IsSingleEliminationTournament`, `isSingleEliminationTournament_antiArborescence_iff`, `players`, `matchVertices`, `IsDirectedWalk`, `reachingPlayers` |
| [`Brackets.lean`](Papers/arxiv_2602_06950/Brackets.lean) | Fig. 1 (`L161–198`), Defs. 3–4 (`L215–231`), Metric remark (`L232`), `res` (`L272`), Lemmas 3.4–3.5 | `Bracket`, `modifyBracket`, `ScoringSystem`, `score`, `ResolvesBracket`, `IsResolvingSet`, `metricDim`, `resolvingNumber`, `ScoringSystem.bracketMetricSpace`, `figureTournament` |
| [`LowerBounds.lean`](Papers/arxiv_2602_06950/LowerBounds.lean) | Lemmas 4.1–4.2, Props. 4.3–4.4, Cor. 4.5, Prop. 4.6 | `meetMatch`, `not_isResolvingSet_of_forall_meetMatch_notMem`, `maxPlayerGap_le_metricDim`, `qPair`, `qMax`, `resolvingNumber_gt_one_sub_qPair`, `resolvingNumber_gt_one_sub_two_mul_qMax` |
| [`Subtournaments.lean`](Papers/arxiv_2602_06950/Subtournaments.lean) | Def. 6 (`L499–501`), Lemmas 5.1–5.2, Prop. 5.3, Lemma 5.4, Lemmas 5.5–5.6, Thm. 3 (`L262–266, 633–635`) | `subtournament`, `subScoringSystem`, `isResolvingSet_of_subtournament_lifting`, `liftBracket`, `HasDistinctSubsetSums`, `exists_scoringSystem_metricDim_eq_maxPlayerGap` |
| [`FavoriteTeam.lean`](Papers/arxiv_2602_06950/FavoriteTeam.lean) | Lemma 5.7, Lemma 5.8, Cor. 5.13 | `mem_reachingPlayers_match_of_mem_outNeighbor`, `apply_eq_iff_of_score_modifyBracket_eq`, `isResolvingSet_modifyBracket_players` |
| [`MetricUpperBounds.lean`](Papers/arxiv_2602_06950/MetricUpperBounds.lean) | Lemma 5.9, Prop. 5.10, Lemma 5.11, Thm. 5 (`L772–781`), Thm. 2 (`L250–255, 784–796`) | `exists_liftBracket_of_pairCondition`, `exists_isResolvingSet_of_partition`, `IsUpperBoundVertex`, `metricDim_le_inf_upperBoundVertices`, `metricDim_le_card_players_sub_one`, `starTournament` |
| [`ResolvingUpperBounds.lean`](Papers/arxiv_2602_06950/ResolvingUpperBounds.lean) | Sec. 5.4 (`L821–844`) repaired via `q_min` | `qMin`, `card_bracket_filter_choice`, `winnerCount_eq_prod`, `card_le_one_sub_qMin_mul_card_of_not_isResolvingSet`, `resolvingNumber_le_one_sub_qMin_mul_card_add_one` |
| [`ResolvingCounterexample.lean`](Papers/arxiv_2602_06950/ResolvingCounterexample.lean) | Formal disproof of Thm. 4 (`L280, 824`) & Thm. 9 (`L891`) upper bound | `binaryCounterexample`, `exists_theorem4_hypotheses_inhabited`, `not_forall_resolvingNumber_le_one_sub_qMax_mul_card` |
| [`ResolvingQuarterBound.lean`](Papers/arxiv_2602_06950/ResolvingQuarterBound.lean) | Thm. 9 (`L885–893`), Lemma 7.1, `L921` disproof, Cor. 7.2, 3-player remark (`L927`) | `resolvingNumber_eq_one_sub_qPair_of_hasDistinctSubsetSums`, `resolvingNumber_bounds_and_tightness`, `qPair_le_three_quarters`, `resolvingNumber_gt_one_quarter_mul_card`, `threePlayerTwoMatch`, `exists_threePlayer_resolvingNumber_eq_two`, `qMax_threePlayerTwoMatch`, `not_forall_resolvingNumber_reversed_bounds` |
| [`StandardTournaments.lean`](Papers/arxiv_2602_06950/StandardTournaments.lean) | Def. 2 (`L210`), Fig. 1 dim (`L197`), Thm. 1 (`L242–246, 799–803`), `L282` lower bound | `standardTournament`, `IsStandardTournament`, `IsStandardTournament.oriented_toward_center`, `metricDim_figureTournament`, `isStandardTournament_metricDim_and_universal_resolvingSet`, `IsStandardTournament.resolvingNumber_gt_lower_bound` |
| [`RandomBrackets.lean`](Papers/arxiv_2602_06950/RandomBrackets.lean) | Sec. 6, Problem 1 (`L858–868`) | `resolvedBracketCount`, `resolvedBracketProb`, `maxResolvedProb`, `resolvedBracketProb_le_one_sub_sq_of_isStandardTournament`, `exists_resolvedBracketProb_eq_one_at_half_of_isStandardTournament`, `resolvedBracketCount_le_pow`, `resolvedBracketProb_ones_le_of_isStandardTournament` |
| [`TournamentExamples.lean`](Papers/arxiv_2602_06950/TournamentExamples.lean) | Remarks after Thm. 3 (`L268`) & Cor. 7.2 (`L927`) | `half_card_players_le_metricDim_of_balanced_sink`, `caterpillarTournament`, `maxPlayerGap_caterpillarTournament`, `exists_caterpillarTournament_metricDim_eq_one`, `exists_caterpillarTournament_resolvingNumber_le_half`, `metricDim_threePlayerTwoMatch_ones`, `exists_metricDim_depend_on_scoringSystem` |

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2602_06950'
lake exe axioms --module 'Papers.arxiv_2602_06950'
```

## Formalization Notes

Reference source: Sam Spiro, *Metric Dimensions of March Madness Brackets*, `arXiv:2602.06950`
(`Brackets.tex`, staged 2026-02-06, `CC BY 4.0`).

All counterexamples, disproofs, and repaired bounds below are formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `Papers.arxiv_2602_06950`.

---

### 1. Theorem 4 and Theorem 9: Upper Bound `res(S, σ) ≤ (1 - q_max) * N`

- **Compiled locations**: `Brackets.tex:276–281` (Theorem 4, `\label{resolving with qmax alone}`),
  `Brackets.tex:821–844` (Section 5.4 proof), and `Brackets.tex:885–893` (Theorem 9,
  `\label{appendix resolving}`).
- **Statement discrepancy**: Both Theorem 4 (`line 280`) and Theorem 9 (`line 891`) assert that for
  every single-elimination tournament `S` on at least `2` players with `N` brackets and every scoring
  system `σ`,
  `res(S, σ) ≤ (1 - q_max) * N`,
  where `q_max = max_{a ∈ P(S)} Pr[R(z) = a]` for a uniformly random bracket `R`.
  In the Section 5.4 double-counting proof (`Brackets.tex:838–840`), Claim 2 correctly establishes
  that each bracket `B` with final winner `b = B(z)` occurs in `{Bhat_a | a ∈ P(S)}` for exactly
  `1 / Pr[R(z) = b]` brackets `Bhat`. However, `Brackets.tex:839` concludes
  `1 / Pr[R(z) = b] ≤ q_max⁻¹` from `Pr[R(z) = b] ≤ q_max`, inverting the inequality in the wrong
  direction (`Pr[R(z) = b] ≤ q_max` yields the lower bound `q_max⁻¹ ≤ 1 / Pr[R(z) = b]`).
- **Counterexample & Lean disproof (`ResolvingCounterexample.lean`)**:
  Let `S =` `Papers.arxiv_2602_06950.binaryCounterexample` be the 9-vertex, 5-player binary
  single-elimination tournament with sink `0`, matches `{0, 1, 2, 3}`, players `{4, 5, 6, 7, 8}`,
  and arcs `1 → 0`, `8 → 0`, `2 → 1`, `3 → 1`, `4 → 2`, `5 → 2`, `6 → 3`, `7 → 3`.
  Then `S` has `N = 16` brackets, `Pr[R(0) = 8] = 1 / 2`, and `Pr[R(0) = a] = 1 / 8` for
  `a ∈ {4, 5, 6, 7}`, so `q_max = 1 / 2` (`qMax_binaryCounterexample`) and `(1 - q_max) * N = 8`.
  Meanwhile, `x_{4,6} = 1`, and the `8` brackets `B` with `B(1) ∉ {4, 6}` fail to resolve `S` for
  every scoring system `σ` (Proposition 4.3), giving `res(S, σ) ≥ 9 > 8`
  (`binaryCounterexample_nine_le_resolvingNumber`).
  - `Papers.arxiv_2602_06950.not_forall_resolvingNumber_le_one_sub_qMax_mul_card` proves the
    negation of the literal `q_max` upper bound under standard Lean axioms alone.
  - `Papers.arxiv_2602_06950.exists_theorem4_hypotheses_inhabited` proves that all standing
    hypotheses of Theorems 4 and 9 are jointly inhabited.
- **Repaired upper bound & tightness (`ResolvingUpperBounds.lean`, `ResolvingQuarterBound.lean`)**:
  Replacing `q_max` by `q_min = min_{a ∈ P(S)} Pr[R(z) = a]` repairs the inequality at `line 839`
  (`1 / Pr[R(z) = b] ≤ q_min⁻¹`). Double counting proves `|ℬ| ≤ (1 - q_min) * N` for every
  non-resolving bracket set `ℬ` (`card_le_one_sub_qMin_mul_card_of_not_isResolvingSet`), and hence
  `res(S, σ) ≤ (1 - q_min) * N + 1`
  (`Papers.arxiv_2602_06950.resolvingNumber_le_one_sub_qMin_mul_card_add_one`), where the
  `+ 1` accounts for converting a bound on the maximum non-resolving set size `res(S, σ) - 1` into
  a bound on `res(S, σ)`.
  The sound lower bound (`> (1 - q_pair) * N`) and its distinct-subset-sum tightness
  (`= (1 - q_pair) * N + 1`) from Theorem 9 are formalized in
  `Papers.arxiv_2602_06950.resolvingNumber_bounds_and_tightness`.
- **Related downstream remarks in `Brackets.tex`**:
  - `Brackets.tex:282`: States `(1 - 2 n^{-1}) 2^{n-1} ≤ res(S, σ) ≤ (1 - n^{-1}) 2^{n-1}` for
    standard tournaments as a specialization of Theorem 4. The lower bound holds strictly
    (`Papers.arxiv_2602_06950.IsStandardTournament.resolvingNumber_gt_lower_bound`), while the
    upper-bound invocation depends on Theorem 4's `q_max` step and is not formalized (on standard
    tournaments `q_min = n⁻¹`, so
    `Papers.arxiv_2602_06950.resolvingNumber_le_one_sub_qMin_mul_card_add_one` proves
    `res(S, σ) ≤ (1 - n⁻¹) * 2^{n-1} + 1`).
  - `Brackets.tex:927`: States that the upper bound of Theorem 9 implies there exist tournaments with
    `res(S, σ) ≤ (1 / 2) * N`. Although the deduction from Theorem 9's `q_max` upper bound does not
    go through, the existence claim itself holds for every player count `n ≥ 2` via `threePlayerTwoMatch`
    (`threePlayer_resolvingNumber_le_half`) and `caterpillarTournament n`
    (`exists_caterpillarTournament_resolvingNumber_le_half`), proved directly from Lemma 7.1.
  - Note that the lower bounds `(1 - q_pair) * N < res(S, σ)` and `(1 - 2 * q_max) * N < res(S, σ)`,
    Lemma 7.1 (`tight resolving`), and Corollary 7.2 (`resolving quarter bound`) do not rely on the
    `q_max` upper bound and are proved unconditionally in `LowerBounds.lean` and
    `ResolvingQuarterBound.lean`.

### 2. Reversed Inequalities Remark (`Brackets.tex:921`)

- **Compiled location**: `Brackets.tex:921` (Appendix).
- **Statement discrepancy**: The prose writes `(1 - q_max)N < res(S, σ) ≤ (1 - 2 q_max)N`,
  swapping `(1 - 2 q_max)` and `(1 - q_max)` relative to Theorem 4 (`line 280`). Because this
  statement depends on the Theorem 4 / Theorem 9 upper bound, it is not formalized; instead, on
  `threePlayerTwoMatch` (`N = 4`, `q_max = 1 / 2` by `qMax_threePlayerTwoMatch`), a
  distinct-subset-sum scoring system gives `res(S, σ) = 2`
  (`exists_threePlayer_resolvingNumber_eq_two`), whereas `(1 - q_max)N = 2` and
  `(1 - 2 q_max)N = 0`, refuting both halves simultaneously
  (`threePlayerTwoMatch_refutes_reversed_bounds`,
  `Papers.arxiv_2602_06950.not_forall_resolvingNumber_reversed_bounds`).

### 3. Minor Internal Reference and Notation Notes

- `Brackets.tex:667` (proof of Claim 2 in Lemma 5.8 `\label{favorite team}`): cites
  `\ref{Claim A size}` instead of Claim 1 and
  Proposition 3.3(v).
- `Brackets.tex:702` (Lemma 5.9 `\label{constructing better lifting brackets}`): writes
  `M(\tour) \setminus P(\tour_u)` for `M(\tour) \setminus V(\tour_u)`.
- `Brackets.tex:789` (proof of Theorem 2 `\label{upper bound}`): writes `N^-(x)` for `N^-(x_a)`.
- `Brackets.tex:802` (proof of Theorem 1 `\label{standard}`): writes `\tour_u^n \cong \tour^{n-1}`
  and `P(\tour^n) \setminus P(\tour_u^n)` for a half-subtournament on `n / 2` players (`2^{k-1}`
  when `n = 2^k`) and `P(\tour^n) \setminus P(u)`, respectively; formalized in
  `StandardTournaments.lean` via `standardTournamentSubIso` (`n / 2 = 2^k` players).
