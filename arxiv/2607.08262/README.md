# Primal-Dual Online Algorithms for the Parking Permit Problem

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Christian Coester and Alex Turoczy, *Primal-Dual Online Algorithms for the Parking Permit Problem* (`arXiv:2607.08262`), establishing all theorems, lemmas, and algorithms unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *Primal-Dual Online Algorithms for the Parking Permit Problem*
- **Author(s)**: Christian Coester, Alex Turoczy
- **Copyright**: \Copyright{Christian Coester and Alex Turoczy}
- **Source**: https://arxiv.org/abs/2607.08262 (`arXiv:2607.08262v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This formalization models the general and laminar Parking Permit Problem (PPP) with `K` permit types of positive durations `D_k` and positive costs `C_k`, together with its primal covering integer program, fractional covering LP relaxation, dual packing LP, weak LP duality, and deterministic, fractional, laminar fractional, and randomized (`PMF`-based) online algorithm models. All three main theorems, all eight lemmas (including the appendix recurrence proof), and all three online algorithms from `main.tex` are formalized inside `namespace Papers.arxiv_2607_08262`.

## Modules

- `Papers/arxiv_2607_08262.lean` — Root entrypoint re-exporting all submodules.
- `Papers/arxiv_2607_08262/Defs.lean` — Core problem specifications (`PermitSpec`, `LaminarPermitSpec`), covering LP and dual LP, weak duality (`weak_duality`, `dualObj_le_optFrac`, `dualObj_le_optInt`), offline optima (`optInt`, `optFrac`, `optLaminarInt`, `optLaminarFrac`), and online algorithm interfaces (`DetOnlineAlg`, `FracOnlineAlg`, `LaminarFracOnlineAlg`, `RandOnlineAlg`).
- `Papers/arxiv_2607_08262/DeterministicAlg.lean` — Algorithm 1 (`detPrimalDualAlg`) and Lemma 1 (`detPrimalDualAlg_isCompetitive`).
- `Papers/arxiv_2607_08262/DeterministicLowerBound.lean` — Adversarial catalog `detLowerSpec`, Lemma 2 (`exists_spec_not_detCompetitive_of_lt`, `not_isDetCompetitive_of_lt`), and Theorem 1 (`isLeast_detCompetitiveRatio`).
- `Papers/arxiv_2607_08262/FractionalAlgorithm.lean` — Algorithm 2 (`fracPrimalDualAlg`), exact ratio `fracCompetitiveBound`, and Lemma 3 (`fracPrimalDualAlg_isCompetitive`, `tendsto_fracCompetitiveBound_sub`, `fracCompetitiveBound_le_log_add_five`, `fracPrimalDualAlg_asymptotic_competitive`).
- `Papers/arxiv_2607_08262/Rounding.lean` — Online water-filling normalization (`normalizeFracAlg`), Algorithm 3 (`randomizedRoundingAlg`), Lemma 4 (`expectedCost_randomizedRoundingAlg_le`, `randomizedRoundingAlg_isCompetitive`), randomized primal-dual composition (`randPrimalDualAlg`), Lemma `lem:randomizedupperbound`, and Theorem 2 (`isRandCompetitive_fracCompetitiveBound`, `isRandCompetitive_log_add_const`, `isRandCompetitive_asymptotic`, `isRandCompetitive_isBigO`).
- `Papers/arxiv_2607_08262/Recurrence.lean` — Lower-bound recurrence `lowerBoundSeq` (`S_1 = 1`, `S_{K+1} = S_K + S_K / (exp(S_K) - 1)`), ski-rental identity `lowerBoundSeq_two` (`S_2 = e / (e - 1)`), Lemma 6 (`tendsto_lowerBoundSeq_sub`, `lowerBoundSeq_isLittleO`), and the discrete integrating-factor inequality (`discrete_integrating_factor`).
- `Papers/arxiv_2607_08262/LaminarReduction.lean` — Doubling-duration embedding (`laminarExpandedSpec`, `laminarSimAlg`) and Lemma 5 (`isLaminarFracCompetitive_of_isFracCompetitive`, `isLaminarFracCompetitiveAgainstInt_of_isFracCompetitiveAgainstInt`).
- `Papers/arxiv_2607_08262/LaminarLowerBound.lean` — Inductive laminar lower bound against `optLaminarInt` (`not_isLaminarFracCompetitiveAgainstInt_of_lt`).
- `Papers/arxiv_2607_08262/RandomizedLowerBound.lean` — Randomized-to-fractional expectation reduction (`randToFracAlg`, `randToFracAlg_cost_eq`, `randToFracAlg_isCompetitiveAgainstInt`), Lemma 7 (`not_isFracCompetitive_of_lt_lowerBoundSeq`, `not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq`, `lowerBoundSeq_le_of_isFracCompetitive`), Theorem 3 (`not_isRandCompetitive_of_lt_lowerBoundSeq`, `lowerBoundSeq_le_of_isRandCompetitive`, `randomized_lower_bound_theorem`), and concrete non-degenerate intended-domain witnesses.

## Source-to-Lean Mapping

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_08262.*`) |
| :--- | :--- |
| Preliminaries: PPP IP, Fractional LP, Dual LP, Weak Duality (Section 2) | `PermitSpec`, `LaminarPermitSpec`, `IsIntegralFeasible`, `IsFracFeasible`, `IsDualFeasible`, `weak_duality`, `dualObj_le_optFrac`, `dualObj_le_optInt`, `optInt`, `optFrac`, `optLaminarInt`, `optLaminarFrac` |
| Theorem 1 (`thm:deterministic`, line 167) | `isLeast_detCompetitiveRatio` |
| Theorem 2 (`thm:randomized`, line 173) | `isRandCompetitive_isBigO`, `isRandCompetitive_asymptotic`, `isRandCompetitive_log_add_const`, `isRandCompetitive_fracCompetitiveBound` |
| Theorem 3 (`thm:randLB`, line 179) | `randomized_lower_bound_theorem`, `lowerBoundSeq_le_of_isRandCompetitive`, `not_isRandCompetitive_of_lt_lowerBoundSeq` |
| Algorithm 1 (`alg:kcompetitive`, line 255) | `detPrimalDualAlg` |
| Lemma 1 (`lem:kcompetitivealg`, line 270) | `detPrimalDualAlg_isCompetitive` |
| Lemma 2 (`lem:detalglowerbound`, line 297) | `not_isDetCompetitive_of_lt`, `exists_spec_not_detCompetitive_of_lt` |
| Lemma (`lem:randomizedupperbound`, line 380) | `isRandCompetitive_asymptotic`, `isRandCompetitive_isBigO`, `randPrimalDualAlg_isCompetitive` |
| Algorithm 2 (`alg:onlinefractional`, line 393) | `fracPrimalDualAlg` |
| Lemma 3 (`lem:deterministicfractionalalgorithm`, line 426) | `fracPrimalDualAlg_isCompetitive`, `tendsto_fracCompetitiveBound_sub`, `fracCompetitiveBound_le_log_add_five`, `fracPrimalDualAlg_asymptotic_competitive` |
| Lemma 4 (`lem:randomization`, line 503) | `expectedCost_randomizedRoundingAlg_le`, `randomizedRoundingAlg_isCompetitive` |
| Algorithm 3 (`alg:reduction`, line 511) | `normalizeFracAlg`, `randomizedRoundingAlg` |
| Lemma 5 (`lem:laminarsufficient`, line 546) | `isLaminarFracCompetitive_of_isFracCompetitive`, `isLaminarFracCompetitiveAgainstInt_of_isFracCompetitiveAgainstInt` |
| Lemma 6 (`lem:recurrenceproperty`, line 572 & Appendix A) | `lowerBoundSeq`, `tendsto_lowerBoundSeq_sub`, `lowerBoundSeq_isLittleO` |
| Lemma 7 (`lem:randomizedlowerbound`, line 576) | `not_isFracCompetitive_of_lt_lowerBoundSeq`, `not_isFracCompetitiveAgainstInt_of_lt_lowerBoundSeq`, `lowerBoundSeq_le_of_isFracCompetitive`, `not_isLaminarFracCompetitiveAgainstInt_of_lt` |
