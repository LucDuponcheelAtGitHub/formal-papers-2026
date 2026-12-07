# Long-Lived Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Małgorzata Nowak-Kępczyk
- **Publication**: *Chaos, Solitons and Fractals* (2026), DOI `10.1016/j.chaos.2026.119230`
- **Source**: `arXiv:2609.20416v1` (`NEW.tex`, dated `2026-09-17`)
- **Umbrella module**: `Papers.arxiv_2609_20416` (`Papers/arxiv_2609_20416.lean`)
- **Axiom footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`);
  zero `sorry`s, zero imported megatheorems, and zero open-conjecture hypotheses

## Source & Attribution

- **Title**: *Long-Lived Carpet-Like Transients in Time-Dependent Modular Discrete Laplacian Dynamics*
- **Author(s)**: Małgorzata Nowak-Kępczyk
- **Copyright**: Copyright © 2026 Małgorzata Nowak-Kępczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.20416 (`arXiv:2609.20416v1`); DOI: https://doi.org/10.1016/j.chaos.2026.119230; Chaos, Solitons and Fractals 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical model, observables, algebraic replication theory,
symmetry and envelope inheritance laws, composite-modulus and divisor projections, single-insertion
effective-seed reduction, and higher-odd parity synchronization theorems of `arXiv:2609.20416v1`.

All mathematical definitions, equations, operator identities, geometric and symmetry invariants, and
the formal parity synchronization lemma of Section 3.4.1 (together with its arbitrary-degree
generalization, global multi-step trajectory and observable synchronization consequences, threshold
sharpness counterexamples, and sub-threshold ternary coincidence criterion) are proved in Lean with
standard axioms. Exploratory finite-horizon ($T = 200$, $W = [33, 200]$) numerical simulations,
qualitative visual classifications ("carpet-like regime"), and aggregate median/IQR statistics and
heatmaps evaluated over external seed files archived on Figshare
(`DOI: 10.6084/m9.figshare.32592201`, Sections 2.5, 3.2.2, 3.3, 3.4.2–3.4.5, Section 4, and
Appendices A–B) are empirical computational observations rather than mathematical theorems and are
outside the formalization scope. Concrete trajectories and sharpness witnesses for canonical seeds
(`pointSeed`, `mooreSeed`, `square2Seed`) under `vonNeumannMask`, `diagNeumannMask`, and `mooreMask`,
as well as the exact count of $33$ shared non-trivial binary checkpoints in $2 \le t \le 100$, are
verified directly in Lean.

## Section-to-Module Mapping

| Source section (`NEW.tex`) | Module | Formalized mathematical content |
|:--- |:--- |:--- |
| Section 1, Sections 2.1–2.3, Section 2.4 (recurrence & coincidence) | `Papers/arxiv_2609_20416/Basic.lean` | Lattice configurations `ℤ × ℤ → ℕ`, support and figure, irreflexive finite masks (`IsMask`), mask neighborhoods (`maskNeighborhood`), discrete mask Laplacian (`maskLaplacian`) and degree identity, standard modular representative (`modRep`), time-dependent evolution (`modularStep`, `evolve`) and finite-support preservation, block-periodic schedules (`periodicSchedule`, `IsPeriodicSchedule`), constant schedules (`constSchedule`), non-periodic single-insertion schedules (`singleInsertSchedule`, `not_isPeriodicSchedule_singleInsertSchedule`), periodic-insertion schedules (`periodicInsertSchedule`, minimal period $s + 2$, $s + 1$ binary gap), canonical masks (`vonNeumannMask`, `diagNeumannMask`, `mooreMask`), seed bounding-box classes (`IsSmallSeed`, `IsMediumSeed`, `IsLargeSeed`), canonical seeds (`pointSeed`, `mooreSeed`, `square2Seed`), exact and translated recurrence, and exact configuration coincidence (`ConfigsCoincide`). |
| Section 2.4 & Fig. 7 | `Papers/arxiv_2609_20416/Observables.lean` | Convex bounding polygon (`boundingPolygon`), planar lattice envelope (`latticeEnvelope`), relative density (`relativeDensity`) with $0 \le \rho_t \le 1$, positivity on nonempty finite support, and translation and $\mathrm{GL}_2(\mathbb{Z})$ orientation invariance (`relativeDensity_translate`, `relativeDensity_comp_addEquiv`), trajectory density (`trajDensity`), evaluation windows (`evalWindow`), window mean (`windowMeanDensity`), sample standard deviation (`windowDensitySD`), coefficient of variation (`windowDensityCV`), residue-class frequencies (`residueFreq`), per-residue entropy terms (`residueEntropyTerm`), and color entropy (`colorEntropy`) with nonnegativity, binary-density reduction, and sharp upper bound $H_t \le \log k_t$ (`colorEntropy_evolve_le_log`). |
| Section 2.6, Section 3.1, Sections 3.2.1, 3.2.3 & 3.3 | `Papers/arxiv_2609_20416/AlgebraicStructure.lean` | Lattice translation operators (`translateEnd`), linear Laplacian endomorphism (`laplacianEnd`), commuting-operator multinomial Frobenius identity over $\mathbb{Z}/p\mathbb{Z}$ (`sum_smul_pow_prime_pow`), Frobenius Laplacian identity $L_M^{p^m} = \sum_{v \in M} \tau_{p^m v} - d_M I \pmod p$ (`laplacianEnd_zmod_pow_prime_pow`), local $p$-adic recurrence and global $p$-adic epoch template replication (`zmod_evolve_constSchedule_prime_pow_add`, `support_evolve_constSchedule_prime_pow_replica`, `support_evolve_constSchedule_prime_pow_epoch_replica`), $G_S \cap G_M$ symmetry preservation (`evolve_invariant_of_mask_and_seed_invariant`) and dihedral $D_4$ automorphisms, Minkowski support and convex-hull envelope containment (`support_evolve_subset_minkowski`, `convexHull_support_evolve_subset`), divisor projection (`evolve_mod_eq_constSchedule_of_dvd`), Chinese-remainder trajectory and support decomposition (`chineseRemainder_evolve_constSchedule`, `support_evolve_constSchedule_mul_coprime`, `support_evolve_constSchedule_six`), single-insertion effective-seed replacement (`evolve_singleInsertSchedule_add_two`), and even-modulus collapse (`evolve_singleInsertSchedule_eq_constSchedule_two_of_even`, `evolve_periodicInsertSchedule_eq_constSchedule_two_of_even`). |
| Sections 3.3, 3.4.1 (Lemma & parity table) & 3.4.2 | `Papers/arxiv_2609_20416/ParitySynchronization.lean` | Local odd-modulus parity formula (`modRep_mod_two_of_odd_of_abs_lt`), explicit 9-entry parity table on $[-4, 4]$ (`parity_table_higher_odd`), integer-linearity parity transfer (`modularStep_two_eq_of_mod_two_eq`), Section 3.4.1 degree-4 parity synchronization lemma (`modularStep_mod_two_eq_of_card_eq_four`, `modularStep_two_modularStep_eq_of_card_eq_four`), arbitrary-degree generalization for odd $k, \ell > |M|$ (`modularStep_mod_two_eq_of_card_lt`, `modularStep_two_modularStep_eq_of_card_lt`), global binary-phase state coincidence under $\eta_k$ and $\sigma_{k, s}$ (`evolve_singleInsertSchedule_eq_of_odd_gt_card`, `evolve_periodicInsertSchedule_eq_of_odd_gt_card`), $\{5, 7, 9\}$ and $\{9, 11, 13\}$ synchronization classes, exact coincidence across all $33$ shared checkpoints in $2 \le t \le 100$ (`card_commonBinaryCheckpoints`, `evolve_coincide_on_commonBinaryCheckpoints`), all-time support, polygon, envelope, density, and window-statistic coincidence (`trajDensity_periodicInsertSchedule_eq_of_odd_gt_card`, `windowMeanDensity_periodicInsertSchedule_eq_of_odd_gt_card`, `windowDensitySD_periodicInsertSchedule_eq_of_odd_gt_card`, `windowDensityCV_periodicInsertSchedule_eq_of_odd_gt_card`), threshold sharpness counterexamples, and sub-threshold ternary coincidence characterization (`modularStep_three_mod_two_eq_iff_mem_Icc`). |
