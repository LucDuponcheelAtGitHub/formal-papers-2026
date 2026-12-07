# Formalization of `arXiv:2610.14859`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete Embedding*.

## Formalization Notes

Source: Joaquim Reizi Higuchi, *A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete Embedding*, `arXiv:2610.14859` (preprint draft, version 3, 10 October 2026; `oml_negative_preprint.tex`).

None.

## Source & Attribution

- **Title**: *A Countable Three-Generated Orthomodular Lattice with No $\sigma$-Complete Embedding*
- **Author(s)**: Joaquim Reizi Higuchi
- **Copyright**: Copyright © 2026 Joaquim Reizi Higuchi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14859 (`arXiv:2610.14859v1`, preprint draft version 3, 10 October 2026; `oml_negative_preprint.tex`); arXiv math.LO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

- Every compiled mathematical definition, lemma, proposition, theorem, and counterexample in Sections 1–8 of `oml_negative_preprint.tex` (up to `\end{document}`) is formalized faithfully and verified with zero `sorry`s **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- All definitions and results in `Papers/arxiv_2610_14859/` are isolated inside `namespace Papers.arxiv_2610_14859` and stated over canonical ortholattice, subalgebra, reduced-product, and closed-subspace carriers from `Mathlib`, `TauCeti`, and `PaperLib`.
- Target non-embeddability theorems (`main_theorem`, `sourceOML_no_injective_sigmaComplete`, `sourceOML_no_injective_completeLattice`, and their filter/ultraproduct counterparts) are universe-polymorphic over arbitrary target universes `C : Type u`, avoiding any cardinality or universe restriction on target orthomodular lattices.

## Module Architecture

- `Papers/arxiv_2610_14859.lean` — top-level export module re-exporting all six formalization leaves.
- `Papers/arxiv_2610_14859/FiniteLemmas.lean` — Section 3 finite orthomodular-lattice lemmas.
- `Papers/arxiv_2610_14859/Obstruction.lean` — Section 4 countable Sasaki-orbit obstruction and Section 6 equivalence between countable pairwise-orthogonal suprema and $\sigma$-completeness.
- `Papers/arxiv_2610_14859/EuclideanSpace.lean` — Section 5 finite-dimensional real Hilbert spaces $H_N = \mathbb{R}^N$, $E_N = H_N \oplus_2 H_N$, shift operators $T_N, T_N^*$, generators $p_N, q_N, r_N$, and explicit orthogonal-projection formulas.
- `Papers/arxiv_2610_14859/EuclideanTerms.lean` — Section 5 coordinate terms $a_N, t_N, X_N$, infinitude shift iterates $F_N^n(a_N)$, and support-subspace word bounds $w(t_N) \le K_N(N - 1 - |w|)$.
- `Papers/arxiv_2610_14859/CofiniteSource.lean` — Section 5.1 cofinite reduced product $M_F$, countably infinite three-generated subalgebra $L = L_{3F}$ (`SourceOML`), source identities, and Section 8 alternative quotients over nonprincipal ultrafilters.
- `Papers/arxiv_2610_14859/MainTheorem.lean` — Section 1 and Section 6 main non-embeddability theorem, local orbit-supremum obstruction, Section 8 ultraproduct non-embeddability, and Section 7 ultrafilter Boolean subalgebra counterexample.

## Source-to-Lean Correspondence

| Source Reference | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1,  | `MainTheorem.lean` | `main_theorem`, `main_theorem_with_local_obstruction`, `sourceOML_local_orbit_obstruction`, `sourceOML_exists_local_orbit_obstruction` |
| Section 3,  (`\eqref{eq:dual}`, `\eqref{eq:E}`) | `FiniteLemmas.lean` | `dual_sasakiProj_eq_self`, `sasakiProj_of_le`, `compl_sup_eq_compl_sup_sasakiProj` |
| Section 3,  (`\eqref{eq:adjunction}`, `\eqref{eq:sup}`) | `FiniteLemmas.lean` | `sasakiProj_le_iff_le_sasakiHook`, `sasakiProj_le_iff_sasakiHook`, `isLUB_sasakiProj_image_of_isLUB`, `isLUB_sasakiWord_image_of_isLUB` |
| Section 3,  (`\eqref{eq:compat}`) | `FiniteLemmas.lean` | `commutes_decomp_of_sasakiProj_le`, `sasakiProj_eq_inf_of_decomp`, `commutes_pair_of_sasakiProj_le` |
| Section 3,  | `FiniteLemmas.lean` | `commutant_corner_iff`, `commutant_sup_closed`, `commutant_compl_closed`, `commutant_inf_closed`, `isSubalgebra_commutant`, `commutant_orthomodular`, `sasakiProj_eq_inf_of_commutes`, `closure_le_commutant_of_sasakiProj_le` |
| Section 4,  (`\eqref{eq:source-identities}`) | `Obstruction.lean` | `sasakiProj_image_le_of_isLUB_sasakiOrbit`, `commutes_image_of_isLUB_sasakiOrbit`, `range_le_commutant_of_isLUB_sasakiOrbit`, `map_eq_bot_of_sasakiOrbit_le`, `map_eq_bot_of_orbit_obstruction`, `not_injective_of_orbit_obstruction_sigmaComplete`, `not_injective_of_orbit_obstruction_completeLattice` |
| Section 5.1, ,  | `EuclideanSpace.lean`, `CofiniteSource.lean` | `CoordSpace`, `PairSpace`, `FactorOML`, `shiftMap`, `shiftAdj`, `genP`, `genQ`, `genR`, `CofiniteQuotient`, `cofiniteQuotient_le_iff_exists_ge`, `SourceOML`, `sourceP`, `sourceQ`, `sourceR`, `sourceGenSet_closure_eq_top` |
| Section 5.2, , , ,  | `EuclideanSpace.lean`, `EuclideanTerms.lean`, `CofiniteSource.lean` | `sasakiProj_le_iff_starProjection`, `sasakiProj_lineSubspace`, `termA`, `termT`, `termX`, `termA_eq_line`, `termT_eq_line`, `termX_eq_line`, `starProjection_termA_termX_lastBasisVec`, `sasakiProj_termA_termX_termT`, `coordinates_one`, `sourceA`, `sourceT`, `sourceX`, `sourceA_ne_bot`, `sasakiProj_sourceA_sourceX_sourceT` |
| Section 5.2,  | `EuclideanTerms.lean`, `CofiniteSource.lean` | `stepF`, `stepF_basisVec`, `stepF_lastBasisVec`, `stepF_iterate_termA_of_lt`, `stepF_iterate_termA_of_le`, `stepF_iterate_termA_ne`, `sourceStepF`, `sourceOML_countable`, `sourceOML_infinite` |
| Section 5.3, ,  | `EuclideanSpace.lean`, `EuclideanTerms.lean`, `CofiniteSource.lean` | `qProjFst`, `starProjection_genQ`, `supportSubspace`, `sasakiProj_genP_supportSubspace`, `sasakiProj_genR_supportSubspace`, `sasakiProj_genQ_supportSubspace`, `sasakiWord_termT_le_supportSubspace`, `sasakiWord_termT_le_compl_termA`, `sasakiWord_sourceT_le_compl_sourceA`, `sasakiOrbit_sourceT_le_compl_sourceA` |
| Section 6,  | `Obstruction.lean`, `MainTheorem.lean` | `orthogonal_sigma_implies_sigma`, `nonzero_orthogonal_sigma_implies_sigma`, `sourceOML_no_injective_orthogonalSigmaComplete`, `sourceOML_no_injective_nonzeroOrthogonalSigmaComplete` |
| Section 7,  | `MainTheorem.lean` | `ultrafilterAmbientMap`, `ultrafilterAmbientOrtholatticeHom`, `ultrafilterAmbientMap_injective`, `isLUB_ultrafilterAmbientMap_singletons`, `ultrafilterAmbientMap_univ`, `ultrafilterAmbientRange_internal_vs_ambient_sup`, `ultrafilter_ambient_sup_counterexample` |
| Section 8,  ("Alternative quotients") | `CofiniteSource.lean`, `MainTheorem.lean` | `FilterSourceOML`, `cofiniteToUltraproduct`, `cofiniteToUltraproduct_surjective`, `filterSourceOML_no_injective_sigmaComplete`, `ultraproductSourceOML_no_injective_sigmaComplete`, `exists_ultraproductSourceOML_counterexample` |
