# Tensor Decomposition for Non-Clifford Gate Minimization (`arXiv:2602.15285`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, identities, structural theorems,
constructions, and worked examples of Kirill Khoruzhii, Patrick Gelß, and Sebastian Pokutta,
*Tensor Decomposition for Non-Clifford Gate Minimization* (`arXiv:2602.15285`), verified
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with
zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Tensor Decomposition for Non-Clifford Gate Minimization*
- **Author(s)**: Kirill Khoruzhii, Patrick Gelß, Sebastian Pokutta
- **Copyright**: Copyright © 2026 Kirill Khoruzhii, Patrick Gelß, Sebastian Pokutta (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.15285 (`arXiv:2602.15285`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Carriers Reused

The formalization directly reuses canonical types and theorems from upstream libraries:

- **`CslibFrontier.Foundations.LinearAlgebra.Tensor.Basic`**: `Cslib.Tensor`, `Tensor.bil`,
  `Tensor.restrict`, `Tensor.IsRestriction`, `Tensor.unit`, `Tensor.dsum`, `Tensor.Rank`,
  `Tensor.Rank.dsum`, and `Tensor.Rank.of_isRestriction`.
- **`CslibFrontier.Computability.Circuit.Quantum.Basic`**: `Cslib.Quantum.Gate`, `place`,
  `Gate.hadamard`, `Gate.toffoli`, `Gate.ofInvolutive`, and `Gate.ofPerm_apply`.
- **`TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis`**:
  `LinearMap.BilinForm.IsAlt.exists_basis_toMatrix_eq_J` for Symplectic Gaussian Elimination.
- **`Mathlib`**: third exterior power `⋀[ZMod 2]^3`, `Module.Basis.exteriorPower`,
  `Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec`, `Matrix.card_GL_field`,
  and polynomial Euclidean division `Polynomial.mod_eq_self_iff`.

## Module Structure & Formalized Results

All declarations live under `namespace Papers.arxiv_2602_15285` and are re-exported by
[Papers/arxiv_2602_15285.lean](Papers/arxiv_2602_15285/).

| Module | Paper Section | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2602_15285/Defs.lean) | §§2–3 | `phaseUnitary`, `cczGate`, `gateSynthPhase`, `weightedPhasePoly`, `CliffordPhaseEquiv`, `sigTensor`, `HasWaringRank`, `waringRank`, `IsAltTensor`, `altTensor`, `wedge2`, `tripleWedge`, `sevenSet`, `CPTerm`, `CPDecomp`, `HasCPRank`, `cpRank`, `hasCPRank_iff_exists_tensor_rank` |
| [PhasePolynomial.lean](Papers/arxiv_2602_15285/PhasePolynomial.lean) | §§2–3 | `xor_int_expand`, `parity_zmod8_expand`, `gateSynthPhase_cliffordEquiv_weightedPhasePoly`, `gateSynthPhase_cliffordEquiv_iff_sigTensor_eq`, `cs_three_t_identity`, `ccz_seven_t_identity`, `toffoli_eq_hadamard_ccz_hadamard`, `cubicPhase_cliffordEquiv_iff_altTensor_eq` |
| [SubspaceSymmetry.lean](Papers/arxiv_2602_15285/SubspaceSymmetry.lean) | §§3, 5, 6, App. A | `altTensorSubmoduleEquivExterior`, `altTensorSubmoduleEquivExterior_tripleWedge`, `gl3Action`, `tripleWedge_gl3_invariant`, `tripleWedge_eq_zero_iff_not_linearIndependent`, `tripleWedge_eq_iff_span_eq`, `card_sevenSet_of_linearIndependent`, `tripleWedge_eq_iff_sevenSet_eq`, `card_fano_triangles` (28), `card_inter_sevenSet_cases` (`∈ {0, 1, 3, 7}`), `exists_tripleWedge_of_card_inter_sevenSet_eq_three` |
| [BasisChange.lean](Papers/arxiv_2602_15285/BasisChange.lean) | §4 | `gl_zmod2_generated_by_transvections`, `card_gl_zmod2`, `card_gl_zmod2_eight_gt`, `card_elementary_substitutions`, `actGL`, `monomialCount`, `algebraicThickness`, `cpRank_le_algebraicThickness`, `pfaff4`, `separationExample`, `separationExample_cpRank_eq_three`, `separationExample_algebraicThickness_eq_five`, `cpRank_lt_algebraicThickness_separationExample` |
| [SymplecticReduction.lean](Papers/arxiv_2602_15285/SymplecticReduction.lean) | §5, App. B | `IsAltMatrix`, `wedge2Tensor`, `sum_tripleWedge_shared_factor`, `quadForm_sharedFactor_eq_altMatrix`, `canonicalSymplecticBlock`, `rank_canonicalSymplecticBlock`, `exists_congruence_canonicalSymplecticBlock`, `altMatrix_min_wedge_decomp`, `sge_reduction_shared_factor`, `sgeExampleMatrix`, `sgeExample_step1`, `sgeExample_step2`, `sgeExample_factorization` |
| [FlipGraph.lean](Papers/arxiv_2602_15285/FlipGraph.lean) | §6, App. A | `flipPair_tripleWedge_eq`, `flipPair_involutive`, `plusTriple_raw_tensor_eq`, `plusTriple_tripleWedge_eq`, `splitPair_tripleWedge_eq`, `splitStep_implies_reductionStep_symm`, `split_by_existing_of_plus_and_flips`, `factorSpan_eq_of_flipPlusGL3Connected`, `split_not_reachable_by_flip_plus_gl3` |
| [FlipGraphConnectivity.lean](Papers/arxiv_2602_15285/FlipGraphConnectivity.lean) | App. A | `standardDecomp`, `standardDecomp_allIndep`, `standardDecomp_sum`, `indepFlipGraph_connected_to_standard`, `indepFlipGraph_connected`, `flipGraph_connected` |
| [BilinearGF.lean](Papers/arxiv_2602_15285/BilinearGF.lean) | §7, Fig. 4, Table 2 | `bilinearMapUnitary`, `outputHadamardUnitary`, `bilinearMapUnitary_eq_hadamard_conj_phase`, `bilinearFlip_preserves_sum`, `bilinearPlus_preserves_sum`, `embedBilinearTensor`, `hasCPRank_embedBilinearTensor_of_tensor_rank`, `convTensor_bil_eq_poly_mul`, `gfMultTensor_bil_eq_poly_mod`, `gfMultTensor_isRestriction_convTensor`, `gfMultTensor_rank_of_convTensor_rank`, `convTensor_karatsuba_rank`, `gfMultTensor_gf4_rank_three`, `gfMultTensor_gf4_not_rank_two`, `gfMultTensor_gf64_isRestriction_dsum5`, `gfMultTensor_gf64_rank_fifteen`, `hasCPRank_embed_gf64_fifteen` |
| [WaringTodd.lean](Papers/arxiv_2602_15285/WaringTodd.lean) | §8, App. C | `sevenSetMatrix`, `sigTensor_sevenSetMatrix`, `hasWaringRank_seven_mul_of_hasCPRank`, `waringRank_le_seven_mul_cpRank`, `sigTensor_add_rankOne`, `sigTensor_todd_update_eq`, `hasWaringRank_remove_zero_row`, `hasWaringRank_remove_dup_rows`, `qft4_linear_xor_cancels_cs` |

## Formalization Notes

1. **Mod-8 quadratic sign in Eq. `eq:weighted-poly` (`main.tex:272, 286`, `arXiv:2602.15285`)**:
   In `ℤ/8ℤ`, expanding the Boolean XOR `x_i ⊕ x_j` yields `x_i + x_j - 2 x_i x_j` (so the exact
   quadratic coefficient from summing `m` parity terms is `-2 Q_{ij}` rather than `+2 Q_{ij}` as
   written in Eq. `eq:weighted-poly`). Since `-2 ≡ +2 (mod 4)`, the difference `4 Q_{ij} x_i x_j`
   is a diagonal Clifford phase (`CZ` gates), so `gateSynthPhase A` and `weightedPhasePoly` are
   always Clifford-equivalent, and the classification in terms of the binary signature tensor
   `sigTensor A` holds verbatim. This is proved in
   `Papers.arxiv_2602_15285.parity_zmod8_expand`,
   `Papers.arxiv_2602_15285.gateSynthPhase_cliffordEquiv_weightedPhasePoly`, and
   `Papers.arxiv_2602_15285.gateSynthPhase_cliffordEquiv_iff_sigTensor_eq`.

2. **Realizing splits via plus transitions and flips (`main.tex:892–895, 905`, `arXiv:2602.15285`)**:
   Appendix A notes that a split `(u, v, w) ↦ (u, v, w'), (u, v, w + w')` is the inverse of a
   reduction (`main.tex:892`) and remarks (`main.tex:895`) that a split can be realized by a plus
   transition followed by a flip. When `w'` already appears as a factor of a second term
   `(u₂, v₂, w')`, splitting `(u₁, v₁, w₁)` by `w'` is indeed realized by 1 plus transition
   followed by 2 flips (with `GL(3, 2)` slot swaps and permutations), proved in
   `Papers.arxiv_2602_15285.split_by_existing_of_plus_and_flips`. However, flips, two-term plus
   transitions, `GL(3, 2)` transformations, permutations, and their inverses all preserve the
   ambient linear span `factorSpan L` with exact equality
   (`Papers.arxiv_2602_15285.factorSpan_eq_of_flipPlusGL3Connected`), so a split introducing a
   vector `w' ∉ factorSpan L` cannot be realized by two-term plus transitions and flips alone;
   `Papers.arxiv_2602_15285.split_not_reachable_by_flip_plus_gl3` gives an explicit 2-term
   non-degenerate counterexample on `𝔽₂⁷`. Because every split is already the exact reverse of a
   pairwise reduction (`Papers.arxiv_2602_15285.splitStep_implies_reductionStep_symm`), the
   undirected flip graph (generated by flips, reductions, plus transitions, and `GL(3, 2)` /
   permutation equivalence) is unconditionally connected—and every intermediate decomposition along
   the path to `standardDecomp S` stays strictly within linearly independent triples
   (`Papers.arxiv_2602_15285.indepFlipGraph_connected`,
   `Papers.arxiv_2602_15285.flipGraph_connected`).

3. **Empirical benchmark tables (`main.tex` Tables 1–2, Figs. 3, 5)**:
   Experimental runtimes and randomized heuristic search outputs from the authors' C++ solver
   (`polytof`) are empirical benchmark measurements outside formal theorem proving. Every
   mathematical definition, algebraic identity, complexity bound, and concrete structural example in
   the paper—including the 6-variable separation `r_cp = 3 < 5 = algebraicThickness`, Appendix B's
   SGE worked example, Appendix C's `QFT₄` linear-XOR cancellation identity, Karatsuba `3^k`,
   `GF(2²)` exact rank 3 (Fig. 4), and `GF(2⁶)` direct field-tensor rank 15 (`main.tex:586`,
   Table 2)—is formally proved under standard Lean axioms.
