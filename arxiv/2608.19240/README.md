# Formalization of `arXiv:2608.19240`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vasily Stodolsky, *A Nonmonotone Real-Rootedness Set for Symmetric
Imaginary Shifts* (`arXiv:2608.19240`, Version 0.1.3, August 13, 2026; `math.CV`).

All mathematical definitions, intermediate certificates, and every assertion of Theorem 2.1 in `nonmonotone_imaginary_shifts.tex` are
proved faithfully in `namespace Papers.arxiv_2608_19240` solely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Section 7 describes reproducibility provenance and
a companion Python verification script rather than additional mathematical theorems.

## Module Structure

- [`Papers/arxiv_2608_19240.lean`](Papers/arxiv_2608_19240/): Umbrella module re-exporting all
  formalized declarations.
- [`Papers/arxiv_2608_19240/Defs.lean`](Papers/arxiv_2608_19240/Defs.lean): Definitions of `FRat`, `FReal`, `F` (Eq. (1)),
  `shiftAvg`, `A`, `realRootedShiftSet`, `ΩF` (Eq. (2)), and the even quartic reduction
  `PRat`, `PReal`, `AReal` (`A_ω(z) = P_ω(z^2)`), together with reality (`F_coeff_im_eq_zero`),
  evenness (`F_even`), monicity and degree, explicit eight zeros (`eval_F_eq_zero_iff`), and the
  strip bound `|Im z| ≤ 11/25` (`F_zeros_in_strip`).
- [`Papers/arxiv_2608_19240/SturmCertificate.lean`](Papers/arxiv_2608_19240/SturmCertificate.lean): Section 4 exact
  rational expansions (`P_6_25`, `P_3_10`, `P_12_25`; `PRat_6_25`, `PRat_3_10`, `PRat_12_25`),
  exact rational Sturm chains (`sturmSeq_P_6_25`, `sturmSeq_P_3_10`, `sturmSeq_P_12_25`),
  square-freeness (`separable_P_6_25`, `separable_P_3_10`, `separable_P_12_25`), Sturm's theorem
  positive root counts `4, 2, 4` (`card_pos_roots_P_6_25`, `card_pos_roots_P_3_10`,
  `card_pos_roots_P_12_25`), distinct real zero counts `8, 4, 8` (`ncard_real_zeros_A_6_25`,
  `ncard_real_zeros_A_3_10`, `ncard_real_zeros_A_12_25`), and memberships (`mem_ΩF_6_25`,
  `not_mem_ΩF_3_10`, `mem_ΩF_12_25`).
- [`Papers/arxiv_2608_19240/TailAndMain.lean`](Papers/arxiv_2608_19240/TailAndMain.lean): Section 5 conjugate-pair
  squared-modulus identity (`pairModSq_sub`), strict upper-half-plane inequality
  (`norm_F_sub_lt_add`), real-rooted tail `[11/25, ∞) ⊆ ΩF` (`tail_subset_ΩF`), Section 6
  set-theoretic consequences (`not_isUpperSet_ΩF`, `not_ordConnected_ΩF`), and headline
  Theorem 2.1 (`thm_main`).

## Paper-to-Lean Map

| Paper item (`nonmonotone_imaginary_shifts.tex`) | Lean declaration (`Papers.arxiv_2608_19240`) |
|:--- |:--- |
| Eq. (1) `\label{eq:F}` (L158–166) | `FRat`, `FReal`, `F`, `eval_F` |
| Eq. (2) `\label{eq:Aomega}` (L168–173) | `shiftAvg`, `A`, `realRootedShiftSet`, `ΩF` |
| Section 2 symmetry, explicit zeros, strip bound (L176–203) | `F_coeff_im_eq_zero`, `F_even`, `eval_F_eq_zero_iff`, `F_zeros_in_strip` |
| Section 4 quartic reduction & expansions (L293–310) | `PRat`, `PReal`, `AReal`, `A_eq_map_AReal`, `PRat_6_25`, `PRat_3_10`, `PRat_12_25` |
| Section 4 Sturm chains, separability, root counts (L312–345) | `sturmSeq_P_*`, `separable_P_*`, `card_pos_roots_P_*`, `ncard_real_zeros_A_*`, `mem_ΩF_6_25`, `not_mem_ΩF_3_10`, `mem_ΩF_12_25` |
| Section 5 real-rooted tail `[11/25, ∞) ⊆ ΩF` (L353–389) | `pairModSq_sub`, `pairModSq_lt_of_pos`, `norm_F_sub_lt_add`, `tail_subset_ΩF` |
| Section 6 non-up-set & non-interval (L391–401) | `not_isUpperSet_ΩF`, `not_ordConnected_ΩF` |
| Theorem 2.1 `\label{thm:main}` (L175–191) | `thm_main` |

## Source & Attribution

- **Title**: *A Nonmonotone Real-Rootedness Set for Symmetric Imaginary Shifts*
- **Author(s)**: Vasily Stodolsky
- **Copyright**: Copyright © 2026 Vasily Stodolsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.19240 (`arXiv:2608.19240v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
