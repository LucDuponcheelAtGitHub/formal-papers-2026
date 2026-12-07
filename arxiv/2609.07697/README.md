# A Two-Dimensional Counterexample for Kobayashi Completeness of Balanced Domains

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Armen Edigarian's paper
*A two-dimensional counterexample for Kobayashi completeness of balanced domains* (`arXiv:2609.07697`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A two-dimensional counterexample for Kobayashi completeness of balanced domains*
- **Author(s)**: Armen Edigarian
- **Copyright**: Copyright © 2026 Armen Edigarian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.07697 (`arXiv:2609.07697v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Every definition, lemma, proposition, and main theorem in `arXiv:2609.07697` is formalized in full mathematical generality on `ℂ` and `ℂ²` (`Fin 2 → ℂ`) using Mathlib and `PaperLib` canonical carriers (`Complex.IsPlurisubharmonicOn`, `Complex.IsPseudoconvex`, `Complex.IsDomainOfHolomorphy`, `Balanced ℂ`, `gauge`, `Complex.kobayashiDistOn`, `Complex.KobayashiDomain`).

## Section-to-Module Mapping

| Source Section / Result | Lean File | Key Declarations |
| --- | --- | --- |
| umbrella export | [`Papers/arxiv_2609_07697.lean`](Papers/arxiv_2609_07697/) | exports `Potential`, `BalancedDomain`, `KobayashiIncompleteness` |
| §2 (`eq:psi`, `eq:u`), Lemma 2.1 (`lem:convergence`) | [`Potential.lean`](Papers/arxiv_2609_07697/Potential.lean) | `seqA`, `seqR`, `seqM`, `seqD`, `seqTau`, `psi`, `u`, `tendstoLocallyUniformlyOn_sum_psi`, `continuous_u`, `isPlurisubharmonicOn_u`, `u_zero` |
| §2, Lemma 2.2 (`lem:deep`) | [`Potential.lean`](Papers/arxiv_2609_07697/Potential.lean) | `exists_u_seqA_le` |
| §2, Lemma 2.3 (`lem:sublevel`) | [`Potential.lean`](Papers/arxiv_2609_07697/Potential.lean) | `psi_le`, `u_le` |
| §2, Lemma 2.4 (`lem:growth`) | [`Potential.lean`](Papers/arxiv_2609_07697/Potential.lean) | `growthConst`, `tendsto_u_sub_log_norm`, `exists_u_log_growth` |
| §3 (`eq:h`, `eq:v`), Lemma 3.1 (`lem:h`) | [`BalancedDomain.lean`](Papers/arxiv_2609_07697/BalancedDomain.lean) | `h`, `v`, `continuous_h`, `v_eq_log_h`, `isPlurisubharmonicOn_v`, `isPlurisubharmonicOn_h` |
| §3 (`eq:G`), Proposition 3.2 (`prop:G`) | [`BalancedDomain.lean`](Papers/arxiv_2609_07697/BalancedDomain.lean) | `G`, `isOpen_G`, `zero_mem_G`, `balanced_G`, `isConnected_G`, `isBounded_G`, `isPseudoconvex_G`, `isDomainOfHolomorphy_G`, `gauge_G_eq_h`, `continuous_gauge_G`, `kobayashiDomainMetricSpaceOfBalanced`, `kobayashiDomainHomeomorphSubtypeOfBalanced` |
| §4, Lemma 4.1 (`lem:radial`) | [`KobayashiIncompleteness.lean`](Papers/arxiv_2609_07697/KobayashiIncompleteness.lean) | `kobayashiDistOn_radial_le` |
| §4, Lemma 4.2 (`lem:horizontal`) | [`KobayashiIncompleteness.lean`](Papers/arxiv_2609_07697/KobayashiIncompleteness.lean) | `kobayashiDistOn_horizontal_le` |
| §1 / §4, Theorem 1.1 (`thm:main`) | [`KobayashiIncompleteness.lean`](Papers/arxiv_2609_07697/KobayashiIncompleteness.lean) | `P`, `P_mem_G`, `tendsto_P`, `limit_not_mem_G`, `kobayashiDistOn_P_succ_le`, `not_completeSpace_kobayashiDomain_G`, `not_properSpace_kobayashiDomain_G`, `thm_main` |
