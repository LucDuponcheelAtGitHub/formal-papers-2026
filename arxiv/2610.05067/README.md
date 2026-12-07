# Finite Stick-Breaking Sequences (`arXiv:2610.05067v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jan-Tino Brethouwer, Anne Buijsrogge, and Robbert Fokkink, *"Finite stick-breaking sequences"* (`arXiv:2610.05067v2`, math.CO, November 2026; compiled source `finiteBETs.tex`), built on Mathlib's `UnitAddCircle`, `harmonic`, and `unitInterval` probability measure infrastructure. All declarations live strictly in `namespace Papers.arxiv_2610_05067` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Finite Stick Breaking Sequences*
- **Author(s)**: Jan-Tino Brethouwer, Anne Buijsrogge, Robbert Fokkink
- **Copyright**: Copyright © 2026 Jan-Tino Brethouwer, Anne Buijsrogge, Robbert Fokkink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.05067v2 (`arXiv:2610.05067v2`, updated 2026-11-04); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Axioms**: Every theorem and lemma is verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, no extra axioms, no megatheorems, and no open-conjecture hypotheses.
- **Section coverage**: All compiled definitions, inequalities, theorems, lemmas, and canonical examples across Sections 2–6 and Figure 1 of `finiteBETs.tex` are formalized faithfully, including:
  - Circle stick partitions on `UnitAddCircle`, forward/converse splitting realization, and sequence/prefix observables (`Papers/arxiv_2610_05067/CircleSticks.lean`, `Papers/arxiv_2610_05067/StickObservables.lean`).
  - Classical de Bruijn–Erdős harmonic window bounds (Lemma 1), ratio lower bound (Lemma 2), and asymptotic bounds (Eqs. (1)–(3)) (`Papers/arxiv_2610_05067/Basic.lean`).
  - Infinite bisection extension, greedy longest-remaining characterization (Definition 3), `ρ_n ≤ 2`, and dyadic van der Corput stick-length uniqueness and ratio behavior (`Papers/arxiv_2610_05067/VanDerCorput.lean`).
  - The de Bruijn–Erdős–Toulmin sequence `betSeq` (Eq. (5)), odd-part dyadic bijection, greediness, strict monotonicity of `n M_n(b)` and `n m_n(b)`, `SatisfiesAllThreeBounds betSeq` (Eq. (4)), and embedding into `2`-shattering (`Papers/arxiv_2610_05067/GreedyBET.lean`).
  - Finite `(2n - 1)`-BET and `2n`-BET theory (Definition 4; `Papers/arxiv_2610_05067/FiniteOddBET.lean`, `Papers/arxiv_2610_05067/FiniteEvenBET.lean`): explicit `3`-BET non-uniqueness family, canonical `4`-BET uniqueness, impossibility of simultaneous infinite even optimality, Theorem 5 (with intermediate stick lengths in Eq. (15)), and Theorem 6 (with final stick lengths in Eq. (16)).
  - Infinite uniqueness under all three strict bounds (`Papers/arxiv_2610_05067/InfiniteUniqueness.lean`): Lemma 7 (with its displayed bounds in Eq. (18)), breadth-first/eventually greedy tree predicates, and Theorem 8 (uniqueness of `betSeq` for both eventually greedy and greedy sequences, using the descendant-sum identity in Eq. (19)).
  - Concrete `UnitAddCircle` realization `swappedTreeSeq` of Figure 1's swapped eventually greedy tree, verifying all depth `≤ 3` child edges, eventual breadth-first continuation from `n ≥ 6`, non-greediness, and violation of `SatisfiesAllThreeBounds` (`Papers/arxiv_2610_05067/SwappedTree.lean`).
  - Section 6 `k`-shattering processes (`KShatteringProcess`) on general probability spaces `(X, μ)` (`Papers/arxiv_2610_05067/KShattering.lean`): generalized bounds (Lemmas 9 and 10) and `generalizedBETProcess` on `unitInterval` (Lemma 11, Eq. (20)). (Section 6's motivating flat-torus `4`-shattering illustration is geometric narrative rather than a numbered claim; `KShatteringProcess` covers arbitrary probability spaces and `k ≥ 2`.)
- **Formalization notes**: One pointwise vs. cumulative stick-ratio nuance in Section 3 (`finiteBETs.tex:275-276`) is documented with compiling counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| File | Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Papers/arxiv_2610_05067.lean](Papers/arxiv_2610_05067/) | Root re-export module | Re-exports all 10 leaf modules |
| [Papers/arxiv_2610_05067/CircleSticks.lean](Papers/arxiv_2610_05067/CircleSticks.lean) | Circle coordinates, arcs, partitions, splitting | `circleRep`, `circleArc`, `tupleStickLengths`, `tupleCircleSticks`, splitting realization |
| [Papers/arxiv_2610_05067/StickObservables.lean](Papers/arxiv_2610_05067/StickObservables.lean) | Observables, chain realization, greedy predicates | `stickMax`, `stickMin`, `stickRatio`, `exists_seq_of_stickChain`, `IsGreedyStickBreaking`, `SatisfiesAllThreeBounds` |
| [Papers/arxiv_2610_05067/Basic.lean](Papers/arxiv_2610_05067/Basic.lean) | Section 3 classical de Bruijn–Erdős bounds (Lemmas 1–2) | `harmonicDiff`, `one_div_harmonicDiff_le_windowScaledMax`, `limsup_mul_stickMax_ge`, `liminf_mul_stickMin_le`, `limsup_stickRatio_ge_two` |
| [Papers/arxiv_2610_05067/VanDerCorput.lean](Papers/arxiv_2610_05067/VanDerCorput.lean) | Sections 2–3 bisection extension, greedy `ρ_n ≤ 2`, van der Corput | `exists_extension_stickRatio_le_two`, `isGreedyStickBreaking_iff_max_remaining`, `vanDerCorputSeq`, `stickRatio_vanDerCorputSeq_four`, `prefixMaxRatio_vanDerCorputSeq_eq_two` |
| [Papers/arxiv_2610_05067/GreedyBET.lean](Papers/arxiv_2610_05067/GreedyBET.lean) | Sections 2–3, 6 BET sequence and `2`-shattering bridge | `betSeq`, `betWindowEquiv`, `isGreedyStickBreaking_betSeq`, `satisfiesAllThreeBounds_betSeq`, `circleKShatteringProcess` |
| [Papers/arxiv_2610_05067/FiniteOddBET.lean](Papers/arxiv_2610_05067/FiniteOddBET.lean) | Section 4 odd finite BET (Theorem 5) | `oddBETConst`, `IsOddBETSeq`, `example3BET`, `finStickLengths_mid_of_isOddBETSeq`, `exists_isOddBETSeq` |
| [Papers/arxiv_2610_05067/FiniteEvenBET.lean](Papers/arxiv_2610_05067/FiniteEvenBET.lean) | Section 4 even finite BET (Theorem 6) | `evenBETConst`, `IsEvenBETSeq`, `example4BET`, `not_exists_forall_prefixScaledMin_eq_evenBETConst`, `exists_unique_and_greedy_isEvenBETSeq` |
| [Papers/arxiv_2610_05067/InfiniteUniqueness.lean](Papers/arxiv_2610_05067/InfiniteUniqueness.lean) | Section 5 Lemma 7 & Theorem 8 | `stickMax_mem_Ioo_of_satisfiesAllThreeBounds`, `IsBreadthFirstFrom`, `IsEventuallyGreedy`, `stickLengthEquiv_betSeq_of_isEventuallyGreedy` |
| [Papers/arxiv_2610_05067/SwappedTree.lean](Papers/arxiv_2610_05067/SwappedTree.lean) | Section 5 Figure 1 swapped tree | `swappedLength`, `swappedTreeSeq`, `isEventuallyGreedy_swappedTreeSeq`, `not_isGreedyStickBreaking_swappedTreeSeq`, `not_satisfiesAllThreeBounds_swappedTreeSeq` |
| [Papers/arxiv_2610_05067/KShattering.lean](Papers/arxiv_2610_05067/KShattering.lean) | Section 6 `k`-shattering processes & generalized BET (Lemmas 9–11) | `KShatteringProcess`, `KShatteringProcess.inv_sum_le_scaledSup`, `KShatteringProcess.limsup_admissible_measureRatio_ge`, `generalizedBETProcess`, `exists_kShatteringProcess_allThreeBounds` |

## Formalization Notes

Under the standing definitions of Jan-Tino Brethouwer, Anne Buijsrogge, and Robbert Fokkink, *"Finite stick-breaking sequences"* (`arXiv:2610.05067v2`, math.CO; compiled source `finiteBETs.tex`), one assertion in Section 3 requires qualification to distinguish the pointwise stick ratio from its cumulative prefix maximum.

### 1. Pointwise vs. Cumulative Stick Ratio for Equal First Break / van der Corput Sequences

- **Compiled source location**: `finiteBETs.tex:268-276` (Section 3, preceding Section 4's cumulative redefinition at `finiteBETs.tex:302-309`).
- **Source statement**: For a greedy stick-breaking sequence whose first break divides the stick into two equal halves (with stick-length multisets `{1/2, 1/2}`, `{1/2, 1/4, 1/4}`, `{1/4, 1/4, 1/4, 1/4}`, ..., matching the base-`2` van der Corput sequence), the paper states:
  > *"The ratio first reaches 2 when there are three sticks, so `\rho_n = 2` for all `n >= 3`."*
- **Mathematical discrepancy**: Under Section 2's definition `\rho_n(a) = M_n(a) / m_n(a)` (`finiteBETs.tex:88`), which is the pointwise stick ratio used throughout Section 3, all `4` sticks at stage `n = 4` (displayed explicitly as `{1/4, 1/4, 1/4, 1/4}`) have equal length `1/4`, so `\rho_4 = 1 \ne 2`. More generally, at every power of two `n = 2^k` (`k \ge 1`), all `2^k` sticks have length `2^{-k}` and `\rho_{2^k} = 1`. The equality `\rho_n = 2` holds pointwise for all `n \ge 3` that are *not* powers of `2`, and holds unconditionally for all `n \ge 3` under Section 4's cumulative prefix maximum `\max_{1 \le i \le n} (M_i / m_i)`.
- **Lean 4 counterexample & sharp repaired theorems** ([Papers/arxiv_2610_05067/VanDerCorput.lean](Papers/arxiv_2610_05067/VanDerCorput.lean), proved under all standing hypotheses of Section 3):
  - `Papers.arxiv_2610_05067.isGreedyStickBreaking_vanDerCorputSeq`: `vanDerCorputSeq` is injective and greedy (`IsGreedyStickBreaking`).
  - `Papers.arxiv_2610_05067.stickLengths_vanDerCorputSeq_four`: `stickLengths vanDerCorputSeq 4 = {1 / 4, 1 / 4, 1 / 4, 1 / 4}`.
  - `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_four` and `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_four_ne_two`: `stickRatio vanDerCorputSeq 4 = 1` and `stickRatio vanDerCorputSeq 4 ≠ 2`.
  - `Papers.arxiv_2610_05067.stickRatio_four_eq_one_of_isGreedyStickBreaking`: for *any* greedy stick-breaking sequence `a` with equal first break `stickLengths a 2 = {1 / 2, 1 / 2}`, `stickRatio a 4 = 1`.
  - `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_pow_two`: `stickRatio vanDerCorputSeq (2 ^ k) = 1` for all `k : ℕ`.
  - `Papers.arxiv_2610_05067.stickRatio_vanDerCorputSeq_eq_two` (sharp pointwise repair): for `3 ≤ n` with `∀ k : ℕ, n ≠ 2 ^ k`, `stickRatio vanDerCorputSeq n = 2`.
  - `Papers.arxiv_2610_05067.prefixMaxRatio_vanDerCorputSeq_eq_two` (cumulative repair): for all `3 ≤ n`, `prefixMaxRatio (seqPrefix vanDerCorputSeq n) = 2`.
