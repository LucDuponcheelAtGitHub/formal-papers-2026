# Spectral Hyperspaces of Krasner Hyperrings (`arXiv:2602.01309v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amartya Goswami, *Spectral hyperspaces of Krasner hyperrings* (`arXiv:2602.01309v1`, `sskhr.tex`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Spectral hyperspaces of Krasner hyperrings*
- **Author(s)**: Amartya Goswami
- **Copyright**: Copyright © 2026 Amartya Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.01309 (`arXiv:2602.01309v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

All compiled definitions, lemmas, proof steps, and the main theorem of `arXiv:2602.01309v1` (`sskhr.tex`) are formalized in `namespace Papers.arxiv_2602_01309` under standard Lean axioms on canonical shared carriers (`CommKrasnerHyperring`, `KrasnerHyperring`, `NonUnitalKrasnerHyperring`, `Hyperideal`, `Topology.WithLower`, `Topology.IsLower`, and `SpectralSpace`):

1. **Hyperideals and finite-subset hypersums (`sskhr.tex:61-97`, )**:
   - `Papers.arxiv_2602_01309.ofAddSubhypergroup`: over a commutative Krasner hyperring, a canonical subhypergroup closed under left multiplication `r * a ∈ I` forms a two-sided hyperideal.
   - `Papers.arxiv_2602_01309.finsetHadd`, `Papers.arxiv_2602_01309.sumCarrier`, `Papers.arxiv_2602_01309.sumHyperideal`, `Papers.arxiv_2602_01309.sumHyperideal_eq_iSup`, `Papers.arxiv_2602_01309.mem_iSup_iff_exists_finsetHadd`, `Papers.arxiv_2602_01309.mem_iSup_iff_exists_finset_mem_biSup`: for any nonempty family `{I_λ}_{λ ∈ Λ}` of hyperideals of a hyperring `R`, the set of finite-subset hypersums `∑_{λ ∈ Λ} I_λ = {x | x ∈ ∑_{λ ∈ F} a_λ, a_λ ∈ I_λ}` (over nonempty finite subsets `F ⊆ Λ`) is a hyperideal of `R` coinciding with the complete-lattice supremum `⨆ i, I i`.
2. **Proper and maximal hyperideals (`sskhr.tex:98-105`, )**:
   - `Papers.arxiv_2602_01309.IsProper`, `Papers.arxiv_2602_01309.ProperHyperideal`, `Papers.arxiv_2602_01309.isMaximal_iff_eq_or_eq_top`: proper hyperideals (`I ≠ ⊤`, denoted `ℐ⁺_R`) and the characterization of maximal hyperideals as proper hyperideals `M` whose only containing hyperideals are `M` and `⊤`.
   - `Papers.arxiv_2602_01309.exists_le_isMaximal_of_isProper`: every proper hyperideal `I` of a Krasner hyperring `R` is contained in a maximal hyperideal of `R`.
3. **Covers, compact elements, and algebraicity of `ℐ_R` (`sskhr.tex:106-108`)**:
   - `Papers.arxiv_2602_01309.IsLatticeCover`, `Papers.arxiv_2602_01309.isCompactElement_iff_forall_isLatticeCover`: indexed lattice covers `x ≤ ⨆_λ y_λ` and the finite-subcover characterization of compact elements in a complete lattice.
   - `Papers.arxiv_2602_01309.isCompactElement_span_singleton`, `Papers.arxiv_2602_01309.isCompactElement_span_finite`, `Papers.arxiv_2602_01309.eq_sSup_span_singleton`, `Papers.arxiv_2602_01309.isCompactlyGenerated_hyperideal`: singly and finitely generated hyperideals are compact in `Hyperideal R`, every hyperideal is the supremum of singly generated compact hyperideals, and `Hyperideal R` (`ℐ_R`) is an algebraic complete lattice (`IsCompactlyGenerated (Hyperideal R)`).
4. **Quasi-compact, sober, open subspaces of spectral spaces (`sskhr.tex:109-123`, )**:
   - `Papers.arxiv_2602_01309.compactOpens`, `Papers.arxiv_2602_01309.mem_compactOpens_subtype_iff`, `Papers.arxiv_2602_01309.inter_mem_compactOpens`, `Papers.arxiv_2602_01309.isTopologicalBasis_compactOpens_of_isOpen`: for an open subset `S` of a spectral space `X`, the family `𝒪_S` of quasi-compact open subsets of `S` consists of the subsets `T ⊆ S` whose ambient images lie in `𝒪_X`, forms a topological basis of `S`, and is closed under binary intersections.
   - `Papers.arxiv_2602_01309.spectralSpace_of_isOpen`, `Papers.arxiv_2602_01309.spectralSpace_of_isOpenEmbedding`: every quasi-compact, sober, open subspace of a spectral space is spectral.
5. **The lower topology on `ℐ⁺_R` and `ℐ_R` and spectrality of `ℐ⁺_R` (`sskhr.tex:125-177`, , , , , )**:
   - `Papers.arxiv_2602_01309.ProperHyperspace`, `Papers.arxiv_2602_01309.zeroLocus`, `Papers.arxiv_2602_01309.instTopologicalSpaceProperHyperspace`, `Papers.arxiv_2602_01309.instIsLowerProperHyperspace`: the hyperspace `ℐ⁺_R` equipped with the lower topology generated by the subbasic closed sets `𝒱_J = {I ∈ ℐ⁺_R | J ⊆ I}` for `J ∈ ℐ_R`.
   - Step (1): `Papers.arxiv_2602_01309.spectralSpace_hyperspace` proves that `ℐ_R` equipped with the lower topology (`Topology.WithLower (Hyperideal R)`) is spectral via algebraicity of `Hyperideal R` and Priestley's lower-topology spectrality theorem.
   - Step (2): `Papers.arxiv_2602_01309.zeroLocus_eq_empty_iff` (`𝒱_I = ∅ ↔ I = ⊤`), `Papers.arxiv_2602_01309.iInter_zeroLocus` (`⋂_λ 𝒱_{I_λ} = 𝒱_{⨆_λ I_λ}`), `Papers.arxiv_2602_01309.exists_finset_iInter_zeroLocus_eq_empty`, and `Papers.arxiv_2602_01309.instCompactSpaceProperHyperspace` establish quasi-compactness of `ℐ⁺_R` via the Alexander subbasis theorem.
   - Step (3): `Papers.arxiv_2602_01309.closure_singleton_eq_zeroLocus` (`𝒞_I = 𝒱_I`), `Papers.arxiv_2602_01309.isGenericPoint_zeroLocus`, `Papers.arxiv_2602_01309.exists_properHyperspace_eq_zeroLocus_of_isIrreducible_isClosed`, `Papers.arxiv_2602_01309.instQuasiSoberProperHyperspace`, `Papers.arxiv_2602_01309.exists_zeroLocus_separating_of_ne`, `Papers.arxiv_2602_01309.instT0SpaceProperHyperspace`, and `Papers.arxiv_2602_01309.existsUnique_isGenericPoint_of_isIrreducible_isClosed` prove sobriety of `ℐ⁺_R`.
   - Step (4): `Papers.arxiv_2602_01309.singleton_top_eq_Ici_and_closure` (`{R} = 𝒱_R = 𝒞_R`), `Papers.arxiv_2602_01309.isClosed_compl_properHyperideal`, `Papers.arxiv_2602_01309.isOpen_properHyperideal`, and `Papers.arxiv_2602_01309.isOpenEmbedding_toWithLower` prove that `ℐ⁺_R` is an open subhyperspace of `ℐ_R`.
   - Main Theorem: `Papers.arxiv_2602_01309.instSpectralSpaceProperHyperspace`, `Papers.arxiv_2602_01309.spectralSpace_properHyperspace`, and `Papers.arxiv_2602_01309.spectralSpace_properHyperideal_subtype` prove that the hyperspace `ℐ⁺_R` of proper hyperideals of a Krasner hyperring `R` is spectral.
6. **Intended-domain non-vacuity**:
   - `Papers.arxiv_2602_01309.nonvacuity_multivalued_spectral_properHyperspace`: verifies that on the genuinely multivalued commutative Krasner hyperring `NatSignHyper` (`1 + 1 = {2, 0}`), `ProperHyperspace NatSignHyper` is a nontrivial spectral space with distinct proper hyperideals `⊥ < 2ℕ` exhibiting asymmetric specialization.

## Module Structure

- `Papers/arxiv_2602_01309/HyperidealLattice.lean`: hyperideals over commutative Krasner hyperrings, finite-subset hypersums, proper and maximal hyperideals, compact lattice elements, and algebraicity of the complete lattice `Hyperideal R`.
- `Papers/arxiv_2602_01309/SpectralHyperspace.lean`: spectrality of quasi-compact sober open subspaces, the lower topology on `ProperHyperspace R` (`ℐ⁺_R`), Steps (1)–(4), the main spectrality theorem, and multivalued non-vacuity.
- `Papers/arxiv_2602_01309.lean`: top-level umbrella module re-exporting the formalization.

## Formalization Notes

**Paper**: *Spectral hyperspaces of Krasner hyperrings*
**Author**: Amartya Goswami
**Source**: `sskhr.tex` (`arXiv:2602.01309v1`, https://arxiv.org/abs/2602.01309)
