# Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sen-Peng Eu, Zai-Ting Huang, and Louis Kao, *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes* (`arXiv:2609.25742`).

## Source & Attribution

- **Title**: *Zero-Run Spectra of the $(3,2)$ Raney numbers Modulo Primes*
- **Author(s)**: Sen-Peng Eu, Zai-Ting Huang, Louis Kao
- **Copyright**: Copyright © 2026 Sen-Peng Eu, Zai-Ting Huang, Louis Kao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25742v1 (`arXiv:2609.25742v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal results in Sections 1–6 and the $(3,2)$-Raney case of Section 7 are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **General Raney conjecture (Section 7, `conj:raney`)**: The general conjecture for $R_{k,r}(n) \bmod p$ with $p \nmid kr$ is formalized as the canonical predicate `Combinatorics.RaneyZeroRunRecordConjecture` (and `Combinatorics.AllRaneyZeroRunRecordConjecture`) in `PaperLib/Combinatorics/Enumerative/Raney/ZeroRuns.lean`. Its specialization at $(k, r) = (3, 2)$ is proved unconditionally for every prime $p$ (`raneyZeroRunRecordConjecture_three_two_of_prime`), while the general conjecture for arbitrary $(k, r)$ remains open.
- **Informal open problem (Section 7, `prob:combexp`)**: Asking for bijective or combinatorial interpretations of the number-theoretic results on ordered pairs of ternary trees or fighting fish is an open research problem with no formal theorem statement in the source preprint.
- **Statement fidelity**: Every formal statement in `arXiv:2609.25742v1` is formalized faithfully as stated.

## Module Map

| Source Section | Module | Summary |
|:--- |:--- |:--- |
| §1.1, §2 | `Papers/arxiv_2609_25742/Prelim.lean` | `(3,2)`-Raney numbers `tt`, Legendre's formula, elementary base-`p` carry normalization (`normalizeCarries`, `ElementaryCarryStep`), and `linearCarryCount` valuation identities |
| §1.2 | `Papers/arxiv_2609_25742/ZeroRuns.lean` | Finite-prefix maximal zero runs (`IsPrefixMaxZeroRun`), `1`-based run indexing (`HasZeroRun`, `numZeroRunsBefore`, `zeroRunEnd`), and left-to-right maximum bridges for `Combinatorics.IsMaxZeroRun`, `Combinatorics.nthZeroRunLength`, and `Combinatorics.IsLeftToRightMaxAt` |
| §1.2 | `Papers/arxiv_2609_25742/ZeroRunEnumerator.lean` | Truncated zero-run enumerators `zeroRunEnumerator`, summation representations, evaluation and derivative identities at `y = 1`, and concatenation/step recurrences |
| §3 (Part 1) | `Papers/arxiv_2609_25742/ModTwo.lean` | Even Fibbinary parity criterion (`odd_tt_iff`), admissible sets `admissibleModTwoFinset`, Fibonacci cardinalities (`card_admissibleModTwoFinset`), and Jacobsthal complement (`two_pow_sub_one_sub_maxAdmissibleModTwo`) |
| §3 (Part 2) | `Papers/arxiv_2609_25742/ModTwoSpectrum.lean` | Jacobsthal record characterization (`isLeftToRightMaxAt_zmod_two_iff`, `nthZeroRunLength_zmod_two_fib`), closed-form spectrum `z2_eq`, and bivariate generating function `modTwoSpectrumGF_eq` |
| §4 (Part 1) | `Papers/arxiv_2609_25742/ModThree.lean` | Ternary carry lemma (`padicValNat_three_tt_eq_sum_Ico`), weakly increasing ternary words (`IsWeaklyIncreasingTernary`, `ternaryU`), and exact mod-`3` residues (`tt_zmod_three_eq`, `tt_mod_three_eq`) |
| §4 (Part 2) | `Papers/arxiv_2609_25742/ModThreeSpectrum.lean` | Mod-`3` maximal zero runs (`isMaxZeroRun_modThree_internal`, `isMaxZeroRun_modThree_cross`), record lengths and positions (`isLeftToRightMaxAt_modThree_iff`), and spectrum `zeroRunEnumerator_modThree_three_pow` |
| §5 (Part 1) | `Papers/arxiv_2609_25742/ModGeFive.lean` | Multiscale forbidden residue intervals `forbiddenInterval`, odd-scale quotient lemma (`nat_div_sub_eq_ite_mem_forbiddenInterval`), `p`-adic valuation formula (`padicValNat_tt_eq_sum_Ico`), and boundary stability (`boundary_mod_pow_notMem_forbiddenInterval`) |
| §5 (Part 2) | `Papers/arxiv_2609_25742/ModGeFiveSpectrum.lean` | Scale maximal zero runs (`isMaxZeroRun_A`, `isMaxZeroRun_B`), scale separation and record classification (`record_values_mod_three_eq_one_iff`, `record_values_mod_three_eq_two_iff`), scale polynomials `scaleEPoly`, and spectrum `zeroRunEnumerator_prime_pow` |
| §6, §7 | `Papers/arxiv_2609_25742/SupportCount.lean` | Exact nonzero counts `supportCount` (`N_{2,m}`, `N_{3,m}`, `N_{p,m}`), zero-density limits `tendsto_supportCount_div_pow`, equivalence `tt_eq_raney_three_two`, and proof of `Combinatorics.RaneyZeroRunRecordConjecture 3 2 p` for all primes `p` |
| Umbrella | `Papers/arxiv_2609_25742.lean` | Root re-export module for the `arXiv:2609.25742` formalization |

## Shared General Infrastructure

- `PaperLib/Combinatorics/Enumerative/Raney/ZeroRuns.lean` defines generalized Raney numbers `Nat.raney`, maximal zero runs `Combinatorics.IsZeroRunStart` and `Combinatorics.IsMaxZeroRun`, `1`-based run lengths `Combinatorics.nthZeroRunLength`, left-to-right maxima `Combinatorics.IsLeftToRightMaxAt`, the conjecture predicates `Combinatorics.RaneyZeroRunRecordConjecture` and `Combinatorics.AllRaneyZeroRunRecordConjecture`, and unconditional witnesses for `(1, 1)` and `(2, 1, 2)`.
