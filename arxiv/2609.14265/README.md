# Surjectivity of Finite Rank-Capped Enots--Wolley Sequences (`arXiv:2609.14265`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Surjectivity of Finite Rank-Capped Enots--Wolley Sequences*
- **Author**: Nathan Myles Nichols (September 2026)
- **Source**: `arXiv:2609.14265v1` (the source archive)

## Source & Attribution

- **Title**: *Surjectivity of Finite Rank-Capped Enots-Wolley Sequences*
- **Author(s)**: Nathan Myles Nichols
- **Copyright**: Copyright © 2026 Nathan Myles Nichols (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.14265 (`arXiv:2609.14265`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

For each fixed integer $K \ge 2$, the rank-capped Enots--Wolley sequence $\mathrm{EW}[2..K]$
begins with $1, 2$ and thereafter chooses the least unused positive integer $m$ with
$2 \le \omega(m) \le K$ (where $\omega(m)$ is the number of distinct prime divisors of $m$) that
shares a prime factor with its immediate predecessor, is coprime to the term two places earlier,
and introduces a new prime factor absent from its predecessor (equivalently, is the
lexicographically earliest infinite sequence satisfying the rank cap and the two Enots--Wolley
divisibility conditions).

This formalization establishes the paper's main result unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): for every fixed $K \ge 2$, `EnotsWolley.enotsWolleyCapped K`
(and any lexicographically earliest infinite rank-$K$ Enots--Wolley sequence) is a bijection from
$\mathbb{N}$ onto $\{1, 2\} \cup \{m \ge 1 : 2 \le \omega(m) \le K\}$. As noted in the paper, no
claim is made regarding the unrestricted Enots--Wolley sequence. The fixed-order Landau asymptotic
input is obtained from `ArithmeticFunction.uniform_satheSelberg_cardDistinctFactors` in
`PaperLib.NumberTheory.SelbergDelange.SatheSelberg`.

## Section-to-Module Map

| Source section | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Introduction & Section 1 (`00-introduction.tex`, `01-dynamics.tex`, lines 4–95) | [`Defs.lean`](Papers/arxiv_2609_14265/Defs.lean) | Allowed rank set `allowedRankSet`, exact-support queues `exactSupportQueue`, continuation criterion `admitsInfiniteContinuation_concat_iff`, constructive greedy sequence `enotsWolleyCapped`, lexicographic characterization `eq_enotsWolleyCapped_iff_lex_earliest`, initial terms `1, 2, 6, 15, 35, 14` |
| Section 1 (`01-dynamics.tex`, lines 97–227) | [`Dynamics.lean`](Papers/arxiv_2609_14265/Dynamics.lean) | FIFO queue ordering `enotsWolleyCapped_lt_of_mem_exactSupportQueue`, queue exhaustion under infinite service, finite-loss cutoff `eventually_not_isLocallyAdmissibleAt_of_finite`, prime-debut exact pairs `existsUnique_prime_mul_of_isPrimeDebutAt`, prime recurrence `infinite_mem_primeFactors_enotsWolleyCapped`, no finite prime cover `infinite_disjoint_primeFactors_enotsWolleyCapped` |
| Section 2 (`02-defective-support.tex`) | [`DefectiveSupport.lean`](Papers/arxiv_2609_14265/DefectiveSupport.lean) | Saturation `IsSaturated`, eventual full return `eventually_full_return`, tail cutoffs `IsTailCutoff`, episode grammar `episode_length_le_two_and_free_gap` and `isProperTerm_episode`, episode count bound `properTailCount_le_fullTailCount`, top-rank impossibility `card_lt_of_isAllowedSupport_of_not_isSaturated` |
| Section 3 (`03-proper-envelope.tex`) | [`ProperEnvelope.lean`](Papers/arxiv_2609_14265/ProperEnvelope.lean) | Target-outside factorization, near-height proper replacement `properReplacement_lt_index_and_sandwich`, running proper maximum `runningProperMax`, full numerical envelope `fullTerm_lt_min_mul_runningProperMax`, full population bound `fullTailCount_le_fullPopulation`, arbitrarily large proper records `exists_proper_record_gt` |
| Section 4 (`04-record-shadow.tex`) | [`RecordShadow.lean`](Papers/arxiv_2609_14265/RecordShadow.lean) | Proper-value records `IsProperRecord`, two-back blocker bounds `properRecord_local_structure`, record shadow `recordShadowSet`, automatic novelty `exists_lt_eq_of_mem_recordShadowSet`, record necessary inequality `recordShadowCount_sub_fullPopulation_le` |
| Section 5 (`05-counting.tex`, lines 4–154, 266–308) | [`LandauBounds.lean`](Papers/arxiv_2609_14265/LandauBounds.lean) | Fixed-order Landau asymptotic `piEq_isEquivalent_landau`, cumulative bound `exists_piLe_le_landauScale`, uniform window estimate `exists_piLe_div_le_window`, anchor weight `anchorWeight`, prime-avoidance asymptotics `piEqAvoid_isEquivalent_piEq` and `piLeAvoid_isEquivalent_piEq`, uniform moving-mask bound `exists_pairMaskCount_le_uniform` |
| Section 5 (`05-counting.tex`, lines 156–261) | [`FixedAnchors.lean`](Papers/arxiv_2609_14265/FixedAnchors.lean) | Reciprocal anchor sum `tsum_inv_exactSupport_eq_anchorWeight`, fixed-anchor asymptotics `piEqWithAnchors_isEquivalent` and `piLeWithAnchors_isEquivalent` |
| Section 5 (`05-counting.tex`, lines 310–403) | [`RecordSurplus.lean`](Papers/arxiv_2609_14265/RecordSurplus.lean) | Uniform record shadow asymptotic `recordShadowCount_uniform_asymptotic`, full population asymptotic `fullPopulation_min_mul_isEquivalent`, uniform surplus divergence `recordShadowCount_sub_fullPopulation_uniform_tendsto_atTop`, pair ratio asymptotic `recordShadowCount_div_fullPopulation_pair_isEquivalent` |
| Introduction & Section 6 (`00-introduction.tex`, `06-finish.tex`) | [`Surjectivity.lean`](Papers/arxiv_2609_14265/Surjectivity.lean) | Universal queue saturation `isSaturated_of_isAllowedSupport`, finite-cap surjectivity and bijection `range_enotsWolleyCapped`, `bijOn_enotsWolleyCapped`, `enotsWolleyEquiv`, `bijOn_of_lex_earliest`, prime-power exclusion, and concrete `K = 2, 3` witnesses |
| Umbrella module | [`../arxiv-2609.14265.lean`](Papers/arxiv_2609_14265/) | Re-exports all modules of the formalization |
