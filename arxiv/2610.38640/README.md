# Transfer Kernels and the Schur Multiplier (`arXiv:2610.38640v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Franz Lemmermeyer's *"Transfer kernels and the Schur multiplier"* (`arXiv:2610.38640v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero custom axioms.

## Source & Attribution

- **Title**: *Transfer kernels and the Schur multiplier*
- **Author(s)**: Franz Lemmermeyer
- **Copyright**: Copyright © 2026 Franz Lemmermeyer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.38640 (`arXiv:2610.38640v1`); arXiv math.GR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source**: `transfer_final.tex` (782 lines; ending at `\end{document}` on line 782).
- **Scope**: Formalizes all main theorems, propositions, lemmas, corollaries, transfer and capitulation conjectures, and Schur multiplier computations in Sections 1–5:
  - The group-theoretic transfer map $\mathrm{Ver} : G/G' \to H/H'$ via right-coset representatives and its number-field realization matching the ideal class extension map $\iota_{k \to K} : \mathrm{Cl}(k) \to \mathrm{Cl}(K)$ for cyclic everywhere-unramified extensions.
  - Central and stem extensions, Schur covers, standard facts `(F0)`–`(F3)` (cohomological identification $M(G) \simeq+ H_2(G, \mathbb{Z})$, finiteness and annihilation by $|G|$, Hopf's formula, abelian wedge/product formula, cyclic vanishing, and lifting generating sets), the Klein four-group witness ($D_8$, $Q_8$), and Lemma 1 ($\mathrm{coker}(M(G) \to M(G/Z)) \simeq+ Z \cap G'$).
  - Exact Schur multiplier orders for $V_4$, $Q_{2^k}$, $D_{2^k}$, $\mathrm{SD}_k$, and $M_{2^n}$, together with index-$2$ transfer kernel orders for $V_4$, $Q_8$, and $M_{2^n}$.
  - Abelian $2$-group transfer kernel bound (Proposition 3 with equality condition), $|G'| = 2$ transfer kernel bound (Proposition 4), $P$-group quotient lemmas (Lemma 5), and classification of $P$-groups as $Q_8$ and $M_{2^n}$ for $n \ge 4$ (Theorem 6).
  - Homological proof of the exact sequence $0 \to \kappa \to G/G' \to A^\tau \to Q \to 0$, the commutator/abelianization index formula $|G/G'| = p\,|A^\tau|$ (Proposition 10), and the exact index formula $|\ker(\mathrm{Ver}_H)| = (G : H) \cdot |\mathrm{coker}(M(H) \to M(G))|$ for finite groups with $G/H$ cyclic (Theorem 7), its index-$p$ corollaries (Corollary 8, Theorem 2, Conjecture 2, and Conjecture 1), and the number-field synthesis with Iwasawa's unit-norm-index formula (Proposition 9).
  - Historical narrative, external number-field classification tables of Furtwängler–Kisilevsky, Snyder–Benjamin's rank-bound remark, and GAP/SmallGroup computational checks (`[128, 23]`, `[128, 31]`, and orders $\le 256$) mentioned in the prose remarks are background citations/computations outside the formalized theorems.

## Module Structure

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2610.38640/SchurMultiplier.lean` | Section 2 | `IsSchurCover`, `IsMaximalStemExtension`, `schurMultiplier_addEquiv_H2`, `schurMultiplier_hopf_formula`, `schurMultiplier_pi_multiplicative_zmod`, `closure_lifts_eq_top_of_isStemExtension`, `exists_schurCover`, `lemma_key` |
| `Papers/arxiv-2610.38640/SpecificTwoGroups.lean` | Sections 3–4 | `verHom`, `subsingleton_schurMultiplier_modular`, `subsingleton_schurMultiplier_quaternion`, `subsingleton_schurMultiplier_semidihedral`, `natCard_schurMultiplier_dihedral`, `natCard_ker_verHom_kleinFour`, `natCard_ker_verHom_quaternionTwo`, `natCard_ker_verHom_modular` |
| `Papers/arxiv-2610.38640/PGroupsAndSimpleCases.lean` | Section 4 | `prop1_abelian_twoGroup_bound`, `prop1_abelian_twoGroup_eq_iff`, `IsPTypeGroup`, `lemma_cor_a`, `lemma_cor_b`, `theorem_main`, `prop2_commutator_card_two_bound` |
| `Papers/arxiv-2610.38640/TransferHomology.lean` | Section 5 | `indZ`, `augHom`, `normHom`, `tauEnd`, `shortComplexI_shortExact`, `shortComplexII_shortExact`, `tauFixedQuotVerAddEquivCokerSchur` |
| `Papers/arxiv-2610.38640/MainTheorem.lean` | Sections 1, 3, 5 | `verHom_of_rightCoset`, `prop_countp`, `theorem_thmp_exact_sequence`, `theorem_thmp`, `theorem_thmp_pgroup`, `corollary_main_a`, `corollary_main_b`, `corollary_main_c`, `theorem_TM`, `conjecture_Con2`, `group_conjecture_1` |
| `Papers/arxiv-2610.38640/HilbertClassFieldBase.lean` | Sections 1, 3 | `hilbertClassFieldInBase`, `isUnramifiedAt_hilbertClassFieldInBase`, `isGalois_hilbertClassFieldInBase`, `hilbertClassFieldInBase_le_secondHilbertClassField` |
| `Papers/arxiv-2610.38640/ClassFieldTransfer.lean` | Sections 1, 3 | `artin_ver_commutative_of_unramified`, `artin_ver_commutative`, `natCard_ker_extendedHom_eq_natCard_ker_verHom`, `numberField_conjecture_1`, `numberField_capitulation_bound` |
| `Papers/arxiv-2610.38640/ClassFieldCapitulation.lean` | Section 5 | `tateCohomology_units_zero_addEquiv_unitNormQuotient`, `tateCohomology_units_negOne_addEquiv_ker_extendedHom`, `iwasawa_unit_norm_index`, `proposition_3`, `proposition_3_field` |
| `Papers/arxiv-2610.38640.lean` | Root umbrella | Public re-export of all paper modules |

## Formalization Notes

None.
