# Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic Encryption

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jung Hee Cheon, Daehyun Jang, Jaehee Kang, and Hanee Rhee,
*Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic Encryption*
(`arXiv:2606.03191`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2606_03191`.

## Source & Attribution

- **Title**: *Private Embedding Lookup with Encrypted Compact Queries under Fully Homomorphic Encryption*
- **Author(s)**: Jung Hee Cheon, Daehyun Jang, Jaehee Kang, Hanee Rhee
- **Copyright**: Copyright © 2026 Jung Hee Cheon, Daehyun Jang, Jaehee Kang, Hanee Rhee (`\copyrightyear{2027}`)
- **Source**: https://arxiv.org/abs/2606.03191 (`arXiv:2606.03191v3`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

The compiled LaTeX source (`main.tex`) contains Appendices A–E:

- **Appendix A (`CKKS.lean`)**: CKKS negacyclic polynomial rings `R[X] / (X^N + 1)` via
  `AdjoinRoot`, primitive `2N`-th roots of unity `ζ_i = exp(5^i π √(-1) / N)`, the `DFT`
  algebra isomorphism, the `iCoeff` / `Coeff` linear equivalence (and non-multiplicativity for
  `N ≥ 4`), the Vandermonde identities `DFT(p) = V · iCoeff(p)` and `iDFT(z) = Coeff(V⁻¹ · z)`,
  encoding rounding bounds and decoding error linearity, the noise-free ring-degree embedding
  `ι : R_{N/2, Q} →+* R_{N, Q}`, and exact first-`N/2` coefficient concentration under
  `ι(m) - X^{N/2 + 1} ι(m)`.
- **Appendix B (`DCTMatrix.lean`)**: Orthogonality of the `p × p` real DCT-type matrix `D`
  (Lemma B.1), the column identity equating the `j`-th column of `D` to the IVE vector `v(α_j)`
  (Lemma B.2), and exact embedding-table lookup `(M * Dᵀ) *ᵥ v(α_j) = M_j`.
- **Appendix C (`NumericalAnalysis.lean`)**: Forward/backward error decomposition, orthogonal
  invariance of the matrix `L²` operator norm (`Matrix.Norms.L2Operator`), the local Lipschitz
  bound for `v(α)` (Lemma C.2, together with an unconditional unit-circle perturbation-range
  bound for `k |ε| ≤ 1`), the admissible-parameter RMS error theorem (Theorem C.1, its
  measure-theoretic probabilistic lift, and a concrete non-degenerate joint witness), the
  `S(Δ)` equivalence, scale selection (Corollary C.3), the asymptotic parameter relation
  (Corollary C.4), and amortized query-size accounting (Corollary C.5).
- **Appendices D–E (`CKKS.lean`)**: Experimental training hyperparameters and benchmark timing
  tables are empirical and outside formal proof scope; the strided sparse slot bijection
  `Fin 512 × Fin 128 ≃ Fin (2^16)` from Appendix E is formalized in `CKKS.lean`.

## Module Structure

- `Papers/arxiv_2606_03191.lean` — Root re-export module.
- `Papers/arxiv_2606_03191/CKKS.lean` — Appendix A CKKS algebra, encoding, ring packing, and
  Appendix E strided sparse packing layout.
- `Papers/arxiv_2606_03191/DCTMatrix.lean` — Appendix B DCT matrix orthogonality and IVE vector
  representation.
- `Papers/arxiv_2606_03191/NumericalAnalysis.lean` — Appendix C numerical error analysis,
  admissible parameter bounds, and asymptotic query-size corollaries.

## Main Results

| Source reference (`main.tex`) | Lean declaration (`Papers.arxiv_2606_03191.*`) | Summary |
| :--- | :--- | :--- |
| Appendix A.1 (`L274-292`) | `ckksDFT_eq_vandermonde_mulVec_ckksICoeff`, `ckksDFTEquiv`, `ckksIDFT_eq_ckksCoeff_mulVec_inv`, `ckksICoeff_not_mul` | `DFT = V · iCoeff` isomorphism, inverse `iDFT = Coeff ∘ V⁻¹`, and non-multiplicativity of `iCoeff` |
| Appendix A.1 (`L301-329`) | `ckksRoundError_abs_le_half`, `ckksDcd_perturb_sub`, `ckksDcd_scale_eq` | Rounding error `≤ 1/2` and linear decoding perturbation identity |
| Appendix A.6 (`L422-455`) | `ringEmbed`, `ringEmbed_ciphertext_eq`, `ringPack_ciphertext_eq`, `ringPack_first_half_coeffs` | Noise-free ring-degree embedding and exact first-`N/2` coefficient concentration |
| Lemma B.1 (`L555-564`) | `dctMatrix_transpose_mul_self`, `dctMatrix_mem_orthogonalGroup` | Orthogonality `Dᵀ D = I` of the `p × p` DCT-type matrix for even `p` |
| Lemma B.2 (`L663-674`) | `dctMatrix_apply_eq_iveVec`, `dctMatrix_col_eq_iveVec`, `table_lookup_exact` | `j`-th column of `D` equals `v(α_j)` and exact lookup `(M Dᵀ) v(α_j) = M_j` |
| Theorem C.1 (`L794-819`) | `ive_pel_admissible_params`, `ive_pel_admissible_params_of_pow_bound`, `ive_pel_admissible_params_prob`, `ive_pel_admissible_params_nonvacuous` | Multi-slot RMS error bound `≤ 1 / u` under Equation (3) |
| Lemma C.2 (`L860-881`) | `iveVec_lipschitz_sharp`, `iveVec_lipschitz_of_pow_bound`, `pow_sub_bound_of_norm_eq_one` | Local Lipschitz bound `‖v(α + ε) - v(α)‖₂ ≤ C_V ((p + 2) / √12) |ε|` |
| Equation (6) (`L935-944`) | `admissibleParamBound_le_iff_le_scaleSlack` | Equivalence between Equation (3) and `C_0 ≤ S(Δ)` |
| Corollary C.3 (`L946-959`) | `admissibleParamBound_le_iff_deltaMin_le`, `le_scaleSlack_iff_deltaMin_le`, `ive_pel_of_scale_selection` | Scale selection lower bound `Δ ≥ Δ_min` (Equation (7)) |
| Corollary C.4 (`L961-974`) | `log_delta_asymptotic_with_constants`, `log_delta_asymptotic`, `logb_delta_asymptotic_with_constants`, `logb_delta_asymptotic` | Asymptotic scaling `log Δ = log(u C_0 p (1 + √(p / d))) + O(1)` (Equation (8)) |
| Corollary C.5 (`L976-997`) | `amortizedQueryOverhead_eq`, `amortizedQueryOverhead_asymptotic`, `asymptotic_corollaries_nonvacuous` | Exact and asymptotic amortized multiplicative query overhead (with joint sequence witness) |
| Appendix E (`L1230-1242`) | `stridedSlotEquiv`, `stridedSparsePack_apply_lt`, `stridedSparsePack_apply_ge`, `glove300_strided_capacity` | Collision-free strided sparse slot packing layout |
