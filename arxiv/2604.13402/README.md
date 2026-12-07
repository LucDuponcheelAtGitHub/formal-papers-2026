# Affine Subspace Statistics in the Hypercube (`arXiv:2604.13402v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Zixuan Xu's *Affine Subspace Statistics in the Hypercube* (`arXiv:2604.13402v1`, `v2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Zixuan Xu, *Affine Subspace Statistics in the Hypercube*, `arXiv:2604.13402v1` (`v2.tex`).

None.

## Source & Attribution

- **Title**: *Affine Subspace Statistics in the Hypercube*
- **Author(s)**: Zixuan Xu
- **Copyright**: Copyright © 2026 Zixuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13402 (`arXiv:2604.13402v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Formalized source: `v2.tex` (`683` compiled lines; self-contained, no external figure or ancillary files).
- Axioms: every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Open conjectures: Conjectures 5.1 and 5.2 (`\label{conj:flat-s-even}` and `\label{conj:flat-s-1}`) are formulated as `Prop` definitions (`ConjectureFlatSEven` and `ConjectureFlatSOne`) together with verified equivalent asymptotic characterizations, without assuming them as axioms.
- Asymptotic notation notes: in Section 1, the informal $\to$ shorthand in `thm:s-even` (upper bound for fixed $k$ as $d \to \infty$) and `thm:AAG` Item 3 (asymptotic limit $(1 - 2^{-d})^{2^d - 1} \to e^{-1}$ lower-bounding $\lambda(d, 1)$) are formalized with exact upper-bound and lower-bound `Tendsto` statements.

## Module Architecture

| Module | Contents | Key declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_13402/Defs.lean) | Ambient $\mathbb{F}_2^n$, $\mathrm{Gr}(n, d)$, $\mathrm{Aff}(n, d)$ (via `AffineSubspace.flatFinset`), subcubes, and statistics $\lambda^*$, $\lambda$ | `F2Vec`, `grFinset`, `affFinset`, `subcubeFinset`, `flatStat`, `maxFlatStat`, `flatLimit`, `localFlatStat`, `subcubeStat`, `maxSubcubeStat`, `subcubeLimit`, `localSubcubeStat` |
| [`Averaging.lean`](Papers/arxiv_2604_13402/Averaging.lean) | Averaging identities, antitonicity in $n$, limit existence, and $\lambda^*(d, s) \le \lambda(d, s)$ | `localFlatStat_eq_flatStat`, `flatStat_eq_avg_localFlatStat`, `tendsto_maxFlatStat`, `tendsto_maxSubcubeStat`, `flatLimit_le_subcubeLimit` |
| [`Prelims.lean`](Papers/arxiv_2604_13402/Prelims.lean) | Dual counts, rank probabilities $c_n(d, k)$, $c(d, k)$, $c_d$, Proposition 1.2, Fourier transform, Bose–Burton bridge | `flatKernelProb`, `flatRankLimit`, `nonsingularNonzeroProb`, `flatRankLimit_le_flatLimit`, `flatLimit_ge_one_sub_two_pow_neg`, `eventually_flatLimit_odd_ge`, `f2Fourier`, `bose_burton_f2_card`, `bose_burton_subspace_eq` |
| [`HalfIntersection.lean`](Papers/arxiv_2604_13402/HalfIntersection.lean) | Theorem 1.4 (`thm:s-2d-1`): $\lambda^*(d, 2^{d-1}) = 1 - 2^{-d}$ and Remark 3.2 | `evenWeightHyperplane`, `flatStat_evenWeightHyperplane`, `flatStat_two_pow_sub_one_le`, `flatLimit_two_pow_sub_one`, `flatStat_two_pow_sub_one_lt_of_card_ne` |
| [`OddAndOnePoint.lean`](Papers/arxiv_2604_13402/OddAndOnePoint.lean) | Theorems 1.3 and 1.5, Corollary 1.6, Lemma 4.1, Remark 4.2 | `oddFlatStat`, `prob_affFinset_card_inter_odd_le`, `flatLimit_le_half_of_odd`, `symmDegSet`, `odd_card_inter_subcubeToF2_symmDegSet`, `flatLimit_div_pred_le`, `flatLimit_div_succ_le`, `flatLimit_add_one_and_sub_one_gt_of_ge_three` |
| [`EvenCase.lean`](Papers/arxiv_2604_13402/EvenCase.lean) | Theorem 1.1 (`thm:s-even`), Proposition 3.3, Claims 3.4–3.5, bootstrapping bound | `badDirFinset_eq_fourier_support`, `fourier_vanish_two_pow_dvd_card`, `flatLimit_even_le_weak`, `flatLimit_le_bootstrap_tsum`, `flatLimit_even_le`, `eventually_flatLimit_even_le`, `flatLimit_even_one_sub_bounds`, `flatLimit_padicValNat_bounds` |
| [`CubeExtremal.lean`](Papers/arxiv_2604_13402/CubeExtremal.lean) | Theorem 1.7 Item 1 (`thm:AAG`): $\lambda(d, s) = 1 \iff s \in \{0, 2^{d-1}, 2^d\}$ | `subcubeLimit_zero`, `subcubeLimit_two_pow`, `subcubeLimit_eq_one_iff` |
| [`CubeTuran.lean`](Papers/arxiv_2604_13402/CubeTuran.lean) | Theorem 1.7 Item 2 (`thm:AAG`): Turán upper bound on $\lambda(d + 2, d, s)$ | `maxSubcubeStat_add_two_le_turan`, `subcubeLimit_le_turan` |
| [`CubeComparison.lean`](Papers/arxiv_2604_13402/CubeComparison.lean) | Theorem 1.7 Items 3–5 and combined Alon–Axenovich–Goldwasser theorem | `pow_one_sub_two_pow_neg_le_subcubeLimit_one`, `tendsto_pow_one_sub_two_pow_neg`, `exists_o_one_le_subcubeLimit_one`, `nonsingularNonzeroProb_le_subcubeLimit`, `flatRankLimit_le_subcubeLimit`, `alon_axenovich_goldwasser`, `nonvacuity_alon_axenovich_goldwasser_d3` |
| [`ConcludingRemarks.lean`](Papers/arxiv_2604_13402/ConcludingRemarks.lean) | Conjectures 5.1–5.2, mod-$3$ layer and $\mathbb{F}_2^2$-projection separations, joint non-vacuity checks | `ConjectureFlatSEven`, `ConjectureFlatSOne`, `flatLimit_one_bounds`, `flatLimit_lt_subcubeLimit_thirdLayerMajority`, `flatLimit_lt_subcubeLimit_two_pow_sub_two`, `nonvacuity_*` |
| [`../arxiv-2604.13402.lean`](Papers/arxiv_2604_13402/) | Top-level module re-exporting all submodules | All public declarations above |

## Shared Mathematical Foundations

The formalization builds on `Mathlib` and `PaperLib`/`TauCeti` carriers including `Subcube`, `AffineSubspace.flatFinset`, `AffineSubspace.flatPointCount`, `AffineSubspace.card_eq_pow_finrank_direction`, `BooleanFunction.boolEquivZMod2`, `BooleanFunction.boolFunEquivZMod2`, `ZMod.hammingWeight`, `qBinom`, `qBinomConst`, `Projectivization.IsBlockingSet`, `Projectivization.bose_burton_card_le`, `BooleanFunction.zmodFourier`, `Submodule.euclideanDual`, and `SimpleGraph.mul_turanNumber_le`.
