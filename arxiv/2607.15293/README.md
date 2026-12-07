# Structure of the Circular--Dyadic Convolution Error (`arXiv:2607.15293v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Structure of the Circular--Dyadic Convolution Error*
- **Author(s)**: Ben Fauber, Alireza Moradzadeh
- **Copyright**: Copyright © 2026 Ben Fauber, Alireza Moradzadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.15293 (`arXiv:2607.15293v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, and
corollaries in Sections 3--4 and Appendices A--D of `arXiv:2607.15293v1` for real signals of
length $N = 2^m$ modeled on `Fin (2 ^ m) → ℝ` and operators modeled on
`Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ`. All theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Theorem Map

| Paper Reference | Description | Module | Key Lean Declarations |
|:--- |:--- |:--- |:--- |
| Sec. 3.1, Eq. (1) | Circular convolution & DFT diagonalization | `Papers.arxiv_2607_15293.Defs` | `circConv`, `dftVec`, `idftVec`, `dftVec_circConv`, `circConv_eq_idftVec_dftVec_mul` |
| Sec. 3.2--3.3, Eqs. (2)--(4) | Normalized Walsh--Hadamard & dyadic convolution | `Papers.arxiv_2607_15293.Defs` | `bitInner`, `hadamardMatrix`, `hadamardMatrix_mul_self`, `dyadicConv`, `dyadicConv_eq_sqrt_mul_hadamard` |
| Sec. 3.4 | Non-isomorphism $\mathbb{Z}_{2^m} \not\cong (\mathbb{Z}_2)^m$ ($m \ge 2$) | `Papers.arxiv_2607_15293.Defs` | `isEmpty_addEquiv_zmod_twoPow_boolVec` |
| Sec. 4, Eqs. (5)--(7), Def. 3 | Substitution error operator & mismatch permutation $\rho_n$ | `Papers.arxiv_2607_15293.Defs` | `errorSignal`, `circMatrix`, `dyadicMatrix`, `errorMatrix`, `filterDiff`, `rho` |
| Sec. 4.1, Theorem 1 | Zero-error impossibility ($m \ge 2$) & output permutation obstruction | `Papers.arxiv_2607_15293.ZeroErrorAndMatching` | `forall_errorSignal_eq_zero_iff`, `no_output_perm_reconciles`, `thm_zero_error_output` |
| Sec. 4.1, Corollary 2 | Dual input-sensitivity characterization | `Papers.arxiv_2607_15293.ZeroErrorAndMatching` | `errorMatrix_col_eq_zero_iff`, `cor_dual_input` |
| Sec. 4.2, App. A, Theorem 4 | Row-wise matching sets $S_n$, submask rule, and $|S_n| = 2^{\mathrm{popcount}(n \bmod 2^{m-1}) + 1}$ | `Papers.arxiv_2607_15293.ZeroErrorAndMatching` | `matchingSet`, `isSubmask`, `popCount`, `mem_matchingSet_iff_submask`, `card_matchingSet`, `thm_matching_set` |
| Sec. 4.2, Corollary 5 | Extremal matching-set bounds $2 \le |S_n| \le 2^m$ and characterization | `Papers.arxiv_2607_15293.ZeroErrorAndMatching` | `two_le_card_matchingSet`, `card_matchingSet_le_two_pow`, `card_matchingSet_eq_two_pow_iff`, `card_matchingSet_eq_two_iff`, `cor_matching_set_extremes` |
| Sec. 4.3, App. B | Least-significant set bit $\mathrm{lsb}(k)$ & universal $(m+1)$-dimensional zero-error subspace | `Papers.arxiv_2607_15293.NullSpaceAndRank` | `lsb`, `zeroErrorBasisVec`, `zeroErrorSubspace`, `finrank_zeroErrorSubspace`, `zeroErrorSubspace_le_ker` |
| Sec. 4.3, App. C, Theorem 6 | Mismatch group orbits, generic nullity $m + 1$, and generic rank $2^m - m - 1$ | `Papers.arxiv_2607_15293.NullSpaceAndRank` | `mismatchGroup`, `orbit_mismatchGroup_of_ne_zero`, `finrank_ker_symbolicErrorMatrix`, `rank_symbolicErrorMatrix`, `exists_nonzero_poly_rank_errorMatrix`, `volume_rank_errorMatrix_ne_eq_zero` |
| Sec. 4.3, App. C | Non-generic filter characterization & numerical rank examples ($N = 4, 8$) | `Papers.arxiv_2607_15293.NullSpaceAndRank` | `errorMatrix_eq_zero_iff_mem_zeroErrorSubspace`, `rank_errorMatrix_nonGeneric_four`, `rank_errorMatrix_ramp_four`, `rank_errorMatrix_ramp_eight` |
| Sec. 4.4, Eqs. (13)--(16) | Frobenius norm identity & total matching pairs $M(m) = 4 \cdot 3^{m-1}$ | `Papers.arxiv_2607_15293.ExpectedErrorAndAlignment` | `vecNormSq`, `frobeniusNormSq`, `alignmentScalar`, `frobeniusNormSq_errorMatrix`, `totalMatchingPairs`, `totalMatchingPairs_eq` |
| Sec. 4.4, Theorem 7 | Expected squared error $\mathbb{E}[\|\mathbf{e}\|_2^2] = 2 \sigma_u^2 \sigma_v^2 ((2^m)^2 - 4 \cdot 3^{m-1})$ | `Papers.arxiv_2607_15293.ExpectedErrorAndAlignment` | `expected_fixed_filter_error_sq`, `expected_alignmentScalar`, `thm_expected_error_sq` |
| Sec. 4.4, Corollary 8 | Error-to-output energy ratio $2(1 - (3/4)^{m-1})$ and limit $2$ | `Papers.arxiv_2607_15293.ExpectedErrorAndAlignment` | `expected_circConv_normSq`, `cor_error_output_energy_ratio`, `tendsto_error_output_energy_ratio` |
| App. D, Eq. (20), Theorem 9 | Transition matrix $T_{\mathrm{sym}}$, bounds $-2^m \|u\|_2^2 \le Q(u) \le 2^m \|u\|_2^2$, and top eigenspace | `Papers.arxiv_2607_15293.ExpectedErrorAndAlignment` | `transitionCountMatrix`, `transitionSymMatrix`, `alignmentScalar_eq_quadratic_sym`, `neg_two_pow_mul_vecNormSq_le_alignmentScalar`, `alignmentScalar_le_two_pow_mul_vecNormSq`, `thm_alignment_range_and_eigenspace` |
