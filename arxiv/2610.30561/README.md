# Classification of Binary, Ternary and Quaternary Hermitian LCD Codes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the theoretical results, algorithmic correctness proofs, closed-form mass formulas, and next-length lower bounds in Keita Ishizuka, *"Classification of binary, ternary and quaternary Hermitian LCD codes"* (`arXiv:2610.30561v1`).

## Formalization Notes

1. **Section 4, next-length Proposition 4.1 class-count lower bounds** (`arXiv:2610.30561v1`,
   `main.tex:615-619`):
   In applying Proposition 4.1 (`N_{n, k} ≥ L_q[n, k] / ((q - 1)^{n - 1} n!)`) to the next
   unclassified lengths, the text states that Proposition 4.1 yields *"at least `1.2 × 10^{12}`
   classes with `k ≤ 10`"* for binary length `20` and *"at least `7.7 × 10^{12}` classes with
   `k ≤ 8`"* for ternary length `16`. Evaluating the exact closed-form mass formulas `L_2[20, k]`
   and `L_3[16, k]` shows that these two two-digit figures were rounded upward rather than downward:
   - Binary `n = 20`: `1 + ∑_{k=1}^{10} L_2[20, k] / 20! ≈ 1.1827 × 10^{12} < 1.2 × 10^{12}`
     (strictly below `1.2 × 10^{12}`, even including the `k = 0` class and termwise ceilings).
   - Ternary `n = 16`: `1 + ∑_{k=1}^{8} L_3[16, k] / (2^{15} · 16!) ≈ 7.6881 × 10^{12} < 7.7 × 10^{12}`
     (strictly below `7.7 × 10^{12}`, even including the `k = 0` class and termwise ceilings).

   (By contrast, the paper's quaternary Hermitian `n = 14` bound of `2.3 × 10^{12}` and all three
   3-bytes/class storage estimates — `3.5 TB`, `23 TB`, and `7 TB` — are rounded downward from the
   unrounded Proposition 4.1 sums and hold as stated.)

   - **Formal witness theorems** (`Papers/arxiv-2610.30561/NextLengthBounds.lean`):
     `binary_len20_mass_sum_lt`, `binary_len20_ceil_sum_lt`, `binary_len20_numAllLCD_sum_lt`,
     `ternary_len16_mass_sum_lt`, `ternary_len16_ceil_sum_lt`, and `ternary_len16_numAllLCD_sum_lt`.
   - **Proved sharp rounded-down bounds** (`Papers/arxiv-2610.30561/NextLengthBounds.lean`):
     `binary_len20_numEquivLCD_lower_bound` (`≥ 1.18 × 10^{12}`),
     `ternary_len16_numEquivLCD_lower_bound` (`≥ 7.68 × 10^{12}`), and
     `quaternary_len14_numEquivLCD_lower_bound` (`≥ 2.3 × 10^{12}`), together with the storage
     bounds `binary_len20_numEquivLCD_storage_lower_bound` (`≥ 3.5 TB`),
     `ternary_len16_numEquivLCD_storage_lower_bound` (`≥ 23 TB`), and
     `quaternary_len14_numEquivLCD_storage_lower_bound` (`≥ 7 TB`).

## Source & Attribution

- **Title**: *Classification of binary, ternary and quaternary Hermitian LCD codes*
- **Author(s)**: Keita Ishizuka
- **Copyright**: Copyright © 2026 Keita Ishizuka (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30561 (`arXiv:2610.30561v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, lemmas, propositions, theorems, examples, remarks, closed-form mass formulas (`L_2`, `L_3`, `L_4`), and Section 4 numerical lower bounds are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

**Not formalized (computational enumerations):** The paper's large-scale computer classifications (~980 CPU-hours in C using nauty) — specifically the complete classification counts in Table 2, the optimal minimum-distance results in Section 5 / Proposition 5.1, and the parameter tables in Tables 3–17 — are empirical outputs of an external search program and are not re-executed inside Lean.

## Paper-to-Module Mapping

All declarations live in `namespace Papers.arxiv_2610_30561` and are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` linear-coding carriers (`TauCeti.LinearCode`, `RingEquiv.galoisDual`, `Submodule.IsLCD`, `TauCeti.punctureAt`, `TauCeti.shortenAt`, `TauCeti.monomialGroup`, `TauCeti.permutationGroup`, `TauCeti.IsMonomialEquivalent`, `TauCeti.IsPermutationEquivalent`, `qBinom`).

| Paper Section / Result | Lean Module | Key Declarations |
|---|---|---|
| Section 2.1: LCD codes, Gram matrix, Eq. (1) (`eq:hullrank`), Massey criterion, equivalence groups, `N_{n,k} = N_{n,n-k}` | `Papers/arxiv-2610.30561/Defs.lean` | `galoisHull`, `IsGaloisLCD`, `gramMatrix`, `galoisHullDim_eq_sub_rank_gramMatrix`, `isGaloisLCD_iff_isUnit_gramMatrix`, `codeEquivGroup`, `codeAut`, `AreCodeEquivalent`, `numAllLCD`, `numEquivLCD`, `numEquivLCD_sub` |
| Section 2.2: Closed-form mass formulas `L_2[n,k]`, `L_3[n,k]`, `L_4[n,k]` | `Papers/arxiv-2610.30561/MassFormulasBinary.lean`, `MassFormulasTernary.lean`, `MassFormulasQuaternary.lean` | `L2Formula`, `numAllLCD_binary_eq`, `L3Formula`, `numAllLCD_ternary_eq`, `L4Formula`, `numAllLCD_quaternary_eq`, `numAllLCD_quaternary_rat` |
| Section 3.1: Orthogonal projector `P_C`, projector digraph, Bardet–Otmani–Saeed-Taha (2019) Thm. 5 | `Papers/arxiv-2610.30561/Projector.lean` | `projector`, `eq_projector_iff`, `projector_mul_projector`, `projector_galoisDual`, `projectorDigraph`, `isPermutationEquivalent_iff_projectorDigraph_areIso`, `permutationAutEquivProjectorDigraphAut` |
| Section 3.1: Monomial closure `C'`, Lemma 3.1 (`lem:closure`), closure projector digraphs (`q = 3, 4`), Example 3.2 | `Papers/arxiv-2610.30561/Closure.lean` | `closureCode`, `galoisHull_closureCode`, `isGaloisLCD_closureCode_iff`, `closureCode_le_galoisDual`, `ternaryClosureDigraph`, `quaternaryClosureDigraph`, `isMonomialEquivalent_iff_closureProjectorDigraph_blockScalarIso`, `monomialAutEquivClosureDigraphAut`, `exampleC`, `exampleD`, `isMonomialEquivalent_exampleC_exampleD`, `not_isPermutationEquivalent_exampleC_exampleD` |
| Sections 3.3–3.4: Lemma 3.3 (`lem:puncture`), Definition 3.4 (`def:deletion`), Lemma 3.5 (`lem:compat`), Remark 3.10 | `Papers/arxiv-2610.30561/PunctureDeletion.lean` | `isGaloisLCD_punctureAt_iff`, `isGaloisLCD_shortenAt_iff`, `punctureAt_or_shortenAt_isGaloisLCD`, `xor_punctureAt_shortenAt_isGaloisLCD_binary`, `xor_punctureAt_shortenAt_isGaloisLCD_quaternary`, `deletion`, `IsExtension`, `deletion_map_eq`, `remark_ternary_extension_deletion_ne` |
| Section 3.4: Canonical labellings, Definition 3.6 (`def:canonical`), Lemma 3.7 (`lem:cstar`), Lemma 3.8 (`lem:parent`), Theorem 3.9 (`thm:ca`) | `Papers/arxiv-2610.30561/CanonicalAugmentation.lean` | `CanonicalLabelling`, `nonempty_canonicalLabelling`, `canonCoordPerm`, `canonCoordTernary`, `canonCoordQuaternary`, `canonParent`, `canonCoordBinary_equivariant`, `canonCoordTernary_equivariant`, `canonCoordQuaternary_equivariant`, `canonParent_equiv`, `canonical_augmentation_exact_representatives`, `canonical_augmentation_binary`, `canonical_augmentation_ternary`, `canonical_augmentation_quaternary`, `exists_parentTransversal_and_choices` |
| Sections 2.2, 3.5 & 4: Mass-formula check Eq. (2) (`eq:masscheck`), inclusion-exclusion Eq. (3) (`eq:inclexcl`), Proposition 4.1 (`prop:lower`), `k = 1` classification | `Papers/arxiv-2610.30561/CountingAndBounds.lean` | `massCheck_eq_iff`, `massCheck_rat_eq_iff`, `numAllLCD_le_numEquivLCD_mul`, `numAllLCD_div_le_numEquivLCD`, `numEquivLCD_one_zmod_two`, `numEquivLCD_one_zmod_three`, `numEquivLCD_one_quaternary`, `numEquivLCD_add_eq_inclexcl`, `numEquivLCD_eq_inclexcl` |
| Section 4: Next-length lower bounds (`n = 20, 16, 14`), strict upper-bound witnesses (`## Formalization Notes`), and storage estimates | `Papers/arxiv-2610.30561/NextLengthBounds.lean` | `binary_len20_numEquivLCD_lower_bound`, `binary_len20_numAllLCD_sum_lt`, `binary_len20_ceil_sum_lt`, `binary_len20_numEquivLCD_storage_lower_bound`, `ternary_len16_numEquivLCD_lower_bound`, `ternary_len16_numAllLCD_sum_lt`, `ternary_len16_ceil_sum_lt`, `ternary_len16_numEquivLCD_storage_lower_bound`, `quaternary_len14_numEquivLCD_lower_bound`, `quaternary_len14_numEquivLCD_storage_lower_bound` |
