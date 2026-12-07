# Formalization of `arXiv:2606.31526v1`: The Number of Labeled Partial Orders and Topologies on 19 Points

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The number of labeled partial orders and topologies on 19 points*
- **Author(s)**: Rafael Ayala
- **Copyright**: Copyright © 2026 Rafael Ayala (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31526 (`arXiv:2606.31526v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Notes

**External C/`nauty` enumeration**: Every general theorem, bijection, recurrence identity, algorithmic correctness and complexity theorem, CRT primality/fault-detection certificate, small exact poset count (`P(0..3)`, `T(0..3)`, `G(0..2, k)`), and algebraic/modular/magnitude check on the paper's reported numbers is proved unconditionally in Lean. The paper's empirical sweep over the `68,275,077,901,156` unlabeled `15`-point posets (`A000112(15)`) performed externally in C with `genposetg`/`nauty` (`poset_moment_filter`) is not re-executed inside the Lean kernel; the reported constants (`reportedA`, `reportedP15`, `reportedUnlabeled15`, `reportedP19`, `reportedT17`, `reportedT19`, `reportedG15_4`, `reportedG16_0..4`) are defined as exact natural-number constants and checked for consistency with the Erné–Stege formula, the OEIS `A001035` modular congruence modulo `lcm(1..20) = 232,792,560`, and all stated bit-width and digit bounds.

## Module Map

- [Papers/arxiv_2606_31526.lean](Papers/arxiv_2606_31526/): Top-level export module importing all seven leaf modules below.
- [Defs.lean](Papers/arxiv_2606_31526/Defs.lean): Finiteness instances on `Preorder`, `PartialOrder`, `TopologicalSpace`, `LowerSet`, `UpperSet`, and `Order.Antichain`; core counting functions `posetCount`, `topologyCount`, `t0TopologyCount`, `idealCount`, `antichainCount`, `moment`, `PosetClass`, `unlabeledPosetCount`, `autOrder`, `labelingWeight`, the four 61-bit CRT primes, and reported numerical constants.
- [AlexandrovStirling.lean](Papers/arxiv_2606_31526/AlexandrovStirling.lean): Finite Alexandrov correspondence (`Preorder α ≃ TopologicalSpace α`, `PartialOrder α ≃ { t // T0Space t }`), the Stirling transform `eq:stirling` (`topologyCount_eq_sum_stirlingSecond`), `idealCount Q = antichainCount Q`, distributive ideal lattice, relabeling orbit-stabilizer theorem for `eq:moment` (`moment_eq_sum_posetClass`), and exact values for `n ≤ 3`.
- [ErneStege.lean](Papers/arxiv_2606_31526/ErneStege.lean): Constructive proof of the Erné–Stege diagonal moment reduction `eq:reduction` (`posetCount_erneStege_reduction`) for all `N ≥ 1`, plus `N = 19` specializations `eq:p19full`, `eq:Adef`, and `eq:p19`.
- [InsertionHarvest.lean](Papers/arxiv_2606_31526/InsertionHarvest.lean): Admissible one-point insertions `AdmissibleInsertion Q`, child posets `insertPoint Q ins`, Lemma 1 (`idealCount_insertPoint`), admissible region `bStar Q J` (`eq:bstar`), maximal-element and covering-arc updates (`bStar_eq_inf_of_covBy`), deletion bijection `partialOrderSuccEquiv`, labeled and automorphism-weighted harvest identities (`eq:harvest`), and the complete 1-point parent table (`Fin 1`, `G(2, 0..2)`).
- [ModularCRT.lean](Papers/arxiv_2606_31526/ModularCRT.lean): Lucas primality certificates for the four 61-bit CRT primes (`crtPrime1 = 2^61 - 1`), pairwise coprimality, bit-width (`< 2^61`) and product bounds (`2^243 < ∏ p_i < 2^244`, 3-prime products `> 2^182`), CRT reconstruction, 3-prime uniqueness and single-fault detection (`crtReconstruct_single_fault_gt_pow182`), `lcm(1..20)` factorization, OEIS `A001035` congruence, and reported constant magnitude/bound checks (`P(15)`, `A000112(15)`, `T(17)`, `G(16, 0..4)`, `P(19)`, `T(19)`).
- [FastZeta.lean](Papers/arxiv_2606_31526/FastZeta.lean): Down/up zeta transforms on `LowerSet Q`, equivalence with `Order.zetaLowerTransform` / `Order.zetaUpperTransform`, Möbius inversion recovery, `|J(LowerSet Q)| = |Q|`, BHKKNP fast-zeta linear-extension sweeps (`bhkknpDownSweep_eq_downZeta`, `bhkknpUpSweep_eq_upZeta`), and full multi-round `O(d)`-word in-place array sweeps with exact addition counters (`inPlaceDownSweepWithOps`, `inPlaceUpSweepWithOps`).
- [MomentKernel.lean](Papers/arxiv_2606_31526/MomentKernel.lean): Binomial collapse (`eq:collapse`), Proposition 1 (`runMomentKernel`, `prop_moment_transfer_kernel`: exactness for all finite `Q` and `K : ℕ`, four `d`-word working arrays, executed op bound, and `≤ 18 d m K` corollary for `1 ≤ K ≤ |Q|`), Algorithm 1 (`alg:kernel`: shard additivity and exact CRT reconstruction), quadratic `d(d + 1) / 2` chain insertion count (`card_admissibleInsertion_linearOrder`), validation anchors (`moment_sixteen_zero`, `sum_posetClass_classWeight_modEq`, `posetCount_le_topologyCount`, `posetCount_17_erneStege`, `posetCount_18_erneStege`), and concrete witnesses for Figures 2, 4, and 5.

## Upstream Mathematical Foundations Reused

- `Mathlib.Order.UpperLower.{Basic,CompleteLattice,Closure,Principal}`, `Mathlib.Order.Interval.Finset.Defs`, `Mathlib.Order.Birkhoff`, `Mathlib.Order.Partition.Finpartition`, `Mathlib.Topology.{AlexandrovDiscrete,Specialization,Order.UpperLowerSetTopology}`, `Mathlib.Combinatorics.Enumerative.Stirling`, `Mathlib.Data.Nat.ChineseRemainder`, `Mathlib.NumberTheory.LucasPrimality`.
- `PaperLib.Order.UpperLower.{Antichain,Covering}`, `PaperLib.Combinatorics.Enumerative.Twelvefold`, `PaperLib.Order.MobiusInversion.Inversion`, `PaperLib.Order.Extension.LinearExtension`.
