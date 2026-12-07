# Formalization of arXiv:2607.25628v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Paper**: Ibrahim Mian, Shayaan Siddique, *"Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of $\mathbb{Z}$ Has lcm Exceeding 10000"*, `arXiv:2607.25628v1` (July 2026).

## Formalization Notes

**Paper**: Ibrahim Mian, Shayaan Siddique, *"Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of $\mathbb{Z}$ Has lcm Exceeding 10000"*, `arXiv:2607.25628v1` (2026).

None.

## Source & Attribution

- **Title**: *Kernel-Checked Exclusions for the Erdős-Selfridge Odd Covering Problem: Any Odd Covering of $\mathbb{Z}$ Has lcm Exceeding 10000*
- **Author(s)**: Ibrahim Mian, Shayaan Siddique
- **Copyright**: Copyright © 2026 Ibrahim Mian, Shayaan Siddique (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.25628 (`arXiv:2607.25628v1`); arXiv cs.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, intermediate lemmas, computational exclusions, controls, and theorems of `arXiv:2607.25628v1` are formalized in Lean 4 inside `namespace Papers.arxiv_2607_25628` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorem axioms and no native evaluation axioms:

1. **Density and targeting (Sections 2.2, 3, 4.1, 4.2)**: The per-class interval intersection bound `card_filter_mod_le`, the integer and rational density lemmas (`covering_density`, `covering_density_finset`, `covering_density_rat`, `covering_density_ge_one`), the divisor-sum targeting inequalities (`sum_divisors_ge_of_covering`, `not_deficient_of_covering`, `perfect_or_abundant_of_covering`), reduction of integer coverings to `Finset.univ.lcm n` (`odd_lcm_of_odd`, `sum_divisors_lcm_ge_of_coversInt`), covering-number properties (`IsCoveringNumber`), and Erdős's classic period-12 covering system control (`erdos12_coversInt`, `isCoveringNumber_12`).
2. **Abundancy floor and paired-divisor evaluation (Sections 4.3, 4.5)**: The divisor-complement involution `div_div_self`, the constant-fuel paired-divisor sum `sigmaPair` / `sigma100` (`sigmaPair_eq_sigma`, `sigma100_eq_sigma`), the abundancy floor below `945` (`abundancy_floor_945`, `least_odd_abundant_945`), and the first exclusion rung `odd_covering_lcm_ge_945`.
3. **Chinese-Remainder capacity certificates, Table 1 exclusions, and controls (Section 4.4, Appendix A)**: Pairwise-coprime product divisibility over `ℕ` (`prod_dvd_of_coprime`), the Chinese-Remainder uncovered-point bound (`uncovered_card_ge`), monotone product relaxation (`capacity_prod_relax`), the adversary-free capacity exclusion theorems (`capacity_exclusion`, `capacity_exclusion_int`), kernel-checked exclusions for all 23 odd abundant numbers below `10000` (`no_covering_lcm_dvd_945` through `no_covering_lcm_dvd_9765`, `covering_lcm_notMem_oddAbundantBelow10000`), soundness controls at `N = 12`, and method-limit controls at the stragglers `10395`, `12285`, and `17325`.
4. **Enumeration to `10000` and headline exclusion (Sections 1, 4.5, 4.6)**: The strict rung `odd_covering_lcm_gt_945`, the structural Boolean scanner `enumOk`, inductive soundness `enumOk_sound`, the kernel-checked scan `enum_ok_10000`, completeness of the 23-element list (`odd_abundant_le_10000_mem`), absence of odd perfect numbers up to `10000`, and the headline bound `odd_covering_lcm_gt_10000` (`10000 < Finset.univ.lcm n`).
5. **Periodicity and ideal-covering bridges (Section 5)**: Bidirectional equivalence between coverings of `ℤ` and finite checks over `ZMod N` (`coversInt_of_coversZMod`, `coversZMod_of_coversInt`, `forall_not_coversInt_of_range`) with end-to-end smoke tests at `N = 12` and `N = 15`, together with bidirectional transport to ideal-theoretic strict covering systems (`Ideal.IsStrictCoveringSystem`) and the open Erdős–Selfridge odd covering conjecture (`Ideal.ErdosSelfridgeOddCoveringConjecture` in `PaperLib/RingTheory/Ideal/CoveringSystem.lean`), culminating in `fc_odd_strictCoveringSystem_lcm_gt_10000` and the `Int.CongruenceClass.IsCoveringSystem` bridge.

The continuous-integration manifest and environment-inspection scripts listed at the end of Appendix B (`Erdos7/AxiomCheck.lean`, `Erdos7/AxiomAudit.lean`, and `standard verification checks`) are repository build-pipeline utilities rather than mathematical propositions.

## Module Map

- `PaperLib/RingTheory/Ideal/CoveringSystem.lean`: Reusable ideal-theoretic covering predicates `Ideal.IsCoveringSystem` and `Ideal.IsStrictCoveringSystem` over commutative rings, index equivalence invariance, field and subsingleton obstructions, concrete `ℤ` witnesses, and the canonical open conjecture `Ideal.ErdosSelfridgeOddCoveringConjecture`.
- `Papers/arxiv_2607_25628/Density.lean`: Sections 2.2, 3, 4.1, and 4.2 — concrete covering predicates, covering numbers, density and divisor-sum targeting lemmas, lcm reduction, and the period-12 anti-vacuity witness.
- `Papers/arxiv_2607_25628/AbundancyFloor.lean`: Sections 4.3 and 4.5 — divisor-complement involution, constant-fuel paired-divisor evaluator `sigmaPair` / `sigma100`, `abundancy_floor_945`, and `odd_covering_lcm_ge_945`.
- `Papers/arxiv_2607_25628/Capacity.lean`: Section 4.4 — pairwise-coprime product divisibility, Chinese-Remainder uncovered-point bound `uncovered_card_ge`, monotone relaxation `capacity_prod_relax`, `capacity_exclusion`, `capacity_exclusion_int`, and certificate helpers.
- `Papers/arxiv_2607_25628/CapacityInstances.lean`: Section 4.4, Section 2.2, and Appendix A (Table 1) — `oddAbundantBelow10000`, all 23 per-candidate capacity exclusions, `covering_lcm_notMem_oddAbundantBelow10000`, and soundness/straggler controls at `12`, `10395`, `12285`, and `17325`.
- `Papers/arxiv_2607_25628/Enumeration.lean`: Sections 1, 4.4, 4.5, and 4.6 — `odd_covering_lcm_gt_945`, `enumOk`, `enumOk_sound`, `enum_ok_10000`, `odd_abundant_le_10000_mem`, and headline theorem `odd_covering_lcm_gt_10000`.
- `Papers/arxiv_2607_25628/Bridge.lean`: Sections 5.1 and 5.2 — `ZMod N` periodicity bridge, smoke tests, bidirectional `Ideal.IsStrictCoveringSystem` and `Int.CongruenceClass.IsCoveringSystem` transport, and `fc_odd_strictCoveringSystem_lcm_gt_10000`.
- `Papers/arxiv_2607_25628.lean`: Top-level umbrella module re-exporting all modules of the formalization.
