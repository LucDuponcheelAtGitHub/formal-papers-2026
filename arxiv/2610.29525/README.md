# Kobayashi's Problem for Power Semigroups of Inverse Semigroups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Shuolin Liu and Salvatore Tringali, *"Kobayashi's problem for power semigroups of inverse semigroups"* (`arXiv:2610.29525`, submitted 2026-10-21).

## Source & Attribution

- **Title**: *Kobayashi's problem for power semigroups of inverse semigroups*
- **Author(s)**: Shuolin Liu, Salvatore Tringali
- **Copyright**: Copyright © 2026 Shuolin Liu, Salvatore Tringali (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.29525 (`arXiv:2610.29525v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, propositions, theorems, corollaries, remarks, and counterexamples across Sections 1–5 of `main.tex` (stopping at `\end{document}`), together with concrete non-vacuity witnesses on the infinite non-Clifford Brandt semigroup $\mathcal{B}^0(\mathbb{Z}, \mathrm{Fin}\ 2)$.

## Module Architecture & Source Correspondence

- [`Papers/arxiv_2610_29525.lean`](Papers/arxiv_2610_29525/Umbrella.lean) (`Papers.arxiv_2610_29525`):
  - Re-exports `Localizers`, `Infinitary`, and `Finitary`.
  - Solves Problems 1.1–1.3 for inverse semigroups (`Semigroup.HasUniqueInverses`):
    `tamura_shafer_problem_inverse_semigroups`, `kobayashi_problem_inverse_semigroups`,
    `finitary_tamura_shafer_problem_inverse_semigroups`, and
    `finitary_kobayashi_problem_inverse_semigroups`.
- [`Papers/arxiv_2610_29525/Localizers.lean`](Papers/arxiv_2610_29525/Localizers.lean) (Sections 1–3):
  - **Sections 1–2**: `augmentation`, `finAugmentation`, `finAugmentation_toPowerSemigroup`,
    `IsGloballyDetermined`, `IsStronglyGloballyDetermined`, `IsFinitaryGloballyDetermined`,
    `IsFinitaryStronglyGloballyDetermined`, `IsHereditary`, `IsUnionClosed`,
    `powerSemigroup_isHereditary`, `powerSemigroup_isUnionClosed`, `finPowerSemigroup_isHereditary`,
    `finPowerSemigroup_isUnionClosed`.
  - **Section 3**:
    - Definition 3.1: `lLoc`, `rLoc`, `Loc`, `lFix`, `rFix`, `Fix`, `lLoc_singleton_eq_lFix`,
      `lLoc_const_eq`, `mem_lLoc_total_iff`.
    - Proposition 3.2: `iso_preserve_lLoc`, `iso_preserve_rLoc`, `iso_preserve_Loc`.
    - Proposition 3.3: `prop_localizer_and_inclusion`, `prop_localizer_and_inclusion_right`.
    - Remark 3.4: `rem_two_gauge_functions_eq`, `rem_two_gauge_functions_mono` (and right/two-sided variants).
    - Proposition 3.5 & Corollary 3.6: `prop_localizer_and_inclusion_hereditary`, `cor_localizer_and_inclusion_hereditary` (and right/two-sided variants).
    - Section 3 Examples: `example_non_union_closed_localizer` (on $\mathrm{End}(\mathrm{Fin}\ 3)$) and `example_non_monotone_gauge_localizer` (on the 3-element $\min$-semilattice).
    - Proposition 3.8 & Corollary 3.9: `prop_key_property_of_left_localizers`, `prop_key_property_of_right_localizers`, `cor_key_property_of_left_localizers`, `cor_key_property_of_right_localizers`.
    - Proposition 3.10 & Corollary 3.11: `prop_key_property_of_localizers`, `cor_key_property_of_localizers`, `cor_key_property_of_localizers_powerSemigroup`, `cor_key_property_of_localizers_finPowerSemigroup`, `cor_key_property_of_localizers_downset`.
    - Lemma 3.12: `lem_uniqueness_of_localizing_idempotent`.
- [`Papers/arxiv_2610_29525/Infinitary.lean`](Papers/arxiv_2610_29525/Infinitary.lean) (Section 4):
  - Lemma 4.1: `lem_localizers_in_power_semigroups_of_semilattices`.
  - Section 4 Example: `example_strict_inclusion_in_localizer`.
  - Remark 4.3: `rem_singleton_from_sandwich_product`.
  - Proposition 4.4: `prop_singleton_idempotents_and_regularity`.
  - Theorem 4.5: `thm_kobayashi_theorem`.
  - Corollary 4.6: `cor_kobayashi_theorem`, `cor_kobayashi_theorem_mulEquiv`.
  - Corollary 4.7: `cor_tamura_shafer_inverse_semigroups`.
- [`Papers/arxiv_2610_29525/Finitary.lean`](Papers/arxiv_2610_29525/Finitary.lean) (Section 5 & Intended-Domain Witnesses):
  - Lemma 5.1: `lem_finite_separation`, `lem_finite_separation_finset`.
  - Theorem 5.2: `thm_finitary_kobayashi_theorem`.
  - Corollary 5.3: `cor_finitary_kobayashi_for_inverse_semigroups`, `cor_finitary_kobayashi_mulEquiv`.
  - Corollary 5.4: `cor_finitary_tamura_shafer_for_inverse_semigroups`.
  - Brandt semigroup witnesses: `brandtFlip`, `brandtIntFin2_non_clifford`, `brandtIntFin2_kobayashi_witness`, `brandtIntFin2_finitary_kobayashi_witness`.
