# Nine-distance theorem and growth of best-approximation denominators (`arXiv:2608.01443`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Nikita Shulga's preprint *Nine-distance theorem and growth of best-approximation denominators* (`arXiv:2608.01443`, 2026-08-02), proving every mathematical definition, lemma, proposition, theorem, and corollary across Sections 1–6 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2608_01443`.

## Source & Attribution

- **Title**: *Nine-distance theorem and growth of best-approximation denominators*
- **Author(s)**: Nikita Shulga
- **Copyright**: Copyright © 2026 Nikita Shulga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01443 (`arXiv:2608.01443v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

- **Ambient setting**: Arbitrary finite-dimensional real inner-product space $V$ with $d = \dim_{\mathbb{R}} V \ge 1$, discrete full-rank $\mathbb{Z}$-lattice $\mathcal{L} \subset V$, rotation vector $\alpha \in V$, and $N \ge 2$, using canonical `Mathlib` inner-product and `IsZLattice` carriers, `PaperLib` sum-free / kissing-number / Delsarte / Kabatiansky–Levenshtein theories, and `TauCeti` discrete-subgroup and Euclidean Leech lattice results.
- **Section 6 table note**: The comparison table in Section 6 of `9distancesShulga.tex` (lines 1173–1181) lists literature upper bounds on $\sigma_d^> + 1$ for $d \in \{3, 4, 5, 6, 7, 9, 10\}$ for numerical comparison without proofs in the source paper. Every mathematical result proved in Section 6—namely the kissing-number distance bound $g_N(\alpha, \mathcal{L}) \le \sigma_d^> + 1 \le \sigma_d + 1$, the strict kissing refinements $g_N \le 240$ ($\sigma_8^> \le 239$) in dimension $8$ and $g_N \le 196560$ ($\sigma_{24} = 196560$, $\sigma_{24}^> \le 196559$) in dimension $24$, and the asymptotic Kabatiansky–Levenshtein bound $1 + 2^{0.401 d (1 + o(1))}$—is formalized and verified in Lean 4 under standard Lean axioms.
- **Sharpness in dimensions $1, 2, 3$**: Upper bounds $3, 5, 9$ follow from Theorem `numNearestNeighborDists_le_two_pow_add_one`; attainment is verified directly on $\mathbb{Z}^d \subset \mathbb{R}^d$ via rational record-denominator analysis at $\alpha = 3/11$ ($N = 5$, distances $\{1/11, 2/11, 3/11\}$), $\alpha = (3, 8)/29$ ($N = 12$, five distances), and Dettmann's example $\alpha = (27, 97, 514)/1334$ ($N = 58$, nine distances).

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_01443.lean` | Umbrella export | Re-exports all paper modules |
| `Papers/arxiv_2608_01443/Defs.lean` | §1 (`eq:distance-def`, `eq:g-def`, Remark), §2 (`eq:best-def`, `lem:record`), §5 (`\psi`) | `approxErr`, `bestDen`, `bestDen_record`, `nearestNeighborDist`, `numNearestNeighborDists`, `truncMinErr`, isometry invariance |
| `Papers/arxiv_2608_01443/SumFreeAndGrowth.lean` | §3 (`lem:sum-free`, `lem:four-sign`, `thm:growth`, `eq:pairing-recurrence`, `eq:refined-growth`, `cor:growth-rate`) | `card_le_two_pow_sub_one_of_no_three_zero_sum`, `eq_coset_codim_one_of_no_three_zero_sum_card_eq`, `norm_sq_four_sign`, `bestDen_growth`, `bestDen_refined_growth`, `liminf_bestDen_rpow_ge` |
| `Papers/arxiv_2608_01443/StrictKissingAndDistances.lean` | §1/§4 ($\sigma_d^>$, `thm:strict-growth`), §5 (`prop:distance-formula`), §6 (`eq:kissing-distance-bound`) | `IsStrictSphericalCode`, `strictKissingNumber`, `bestDen_strictKissing_growth`, `nearestNeighborDist_eq_min`, `numNearestNeighborDists_eq_one_add_ncard`, `numNearestNeighborDists_le_strictKissingNumber_add_one` |
| `Papers/arxiv_2608_01443/MainTheorems.lean` | §1 (`thm:main`, `thm:nine-distance`), §5 (proof & sharpness Corollary) | `numNearestNeighborDists_le_two_pow_add_one`, `nine_distance_theorem`, `dettmann_example_numNearestNeighborDists_eq_nine`, `optimal_universal_bounds_dim_one_two_three`, `stdIntLattice_one_sqrt_two_growth_rate` |
| `Papers/arxiv_2608_01443/ComparisonBounds.lean` | §6 ($d = 8$, $d = 24$, Kabatiansky–Levenshtein $0.401$) | `strictKissingNumber_eight_le`, `numNearestNeighborDists_eight_le`, `kissingNumber_twentyFour_eq`, `strictKissingNumber_twentyFour_le`, `numNearestNeighborDists_twentyFour_le`, `exists_tendsto_zero_numNearestNeighborDists_le` |

## Formalization Notes

None. All compiled mathematical definitions, lemmas, propositions, theorems, corollaries, and explicit sharpness witnesses in `9distancesShulga.tex` (arXiv:2608.01443, 2026-08-02) formalize faithfully without modification under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
