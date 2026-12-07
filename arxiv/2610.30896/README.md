# Can Reciprocal RIS Perform as Non-Reciprocal RIS?

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, and corollaries of
*"Can Reciprocal RIS Perform as Non-Reciprocal RIS?"* by Matteo Nerini, Juan Vidal Alegría, and
Bruno Clerckx (`arXiv:2610.30896v1`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Can Reciprocal RIS Perform as Non-Reciprocal RIS?*
- **Author(s)**: Matteo Nerini, Juan Vidal Alegría, Bruno Clerckx
- **Copyright**: Copyright © 2026 Matteo Nerini, Juan Vidal Alegría, Bruno Clerckx (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.30896 (`arXiv:2610.30896v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the entire paper (`arXiv:2610.30896v1`, Sections I–V) under standard Lean
axioms, built on the canonical shared carriers `Matrix.unitaryGroup (Fin M) ℂ` and
`Matrix.complexSymmetricUnitarySet (Fin M)`:

1. **Section I — RIS-Aided Wireless System Model and Scattering Constraints**:
   - The end-to-end $N_R \times N_T$ wireless channel $\mathbf{H} = \mathbf{H}_{RT} +
     \mathbf{H}_R \mathbf{\Theta} \mathbf{H}_T$ (Equation (1) and Figure 1(a), `risChannel`).
   - Lossless diagonal RIS (D-RIS) scattering matrices $\mathbf{\Theta} =
     \mathrm{diag}(e^{j\theta_1}, \ldots, e^{j\theta_M})$ with $\theta_m \in [0, 2\pi)$
     (Equation (2), `diagonalPhaseMatrix`, `diagonalRIS`).
   - Lossless reciprocal RIS scattering matrices $\mathcal{S} = \{\mathbf{\Theta} \in
     \mathbb{C}^{M \times M}: \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M,\;
     \mathbf{\Theta} = \mathbf{\Theta}^T\}$ (Equation (3), `reciprocalRIS`, abbreviating
     `Matrix.complexSymmetricUnitarySet (Fin M)`).
   - Lossless non-reciprocal RIS scattering matrices $\mathcal{U} = \{\mathbf{\Theta} \in
     \mathbb{C}^{M \times M}: \mathbf{\Theta}^H \mathbf{\Theta} = \mathbf{I}_M\}$
     (Equation (4), `nonReciprocalRIS`, abbreviating the underlying set of
     `Matrix.unitaryGroup (Fin M) ℂ`).
   - Architecture inclusion hierarchy $\mathcal{D} \subseteq \mathcal{S} \subseteq \mathcal{U}$
     and metric dominance (`diagonalRIS_subset_reciprocalRIS`,
     `reciprocalRIS_subset_nonReciprocalRIS`, `sSup_image_diagonalRIS_le_reciprocalRIS`,
     `sSup_image_reciprocalRIS_le_nonReciprocalRIS`), closure under transposition and conjugate
     transposition, and compactness of $\mathcal{U}$ and $\mathcal{S}$
     (`isCompact_nonReciprocalRIS`, `isCompact_reciprocalRIS`).

2. **Section II — Reciprocal Versus Non-Reciprocal RIS**:
   - **Definition 1 (, Equation (5))**: Performance equivalence between
     reciprocal and non-reciprocal RIS (`IsOptimalNonReciprocal`,
     `ReciprocalPerformsAsNonReciprocal`, `maxNonReciprocalMetric`,
     `reciprocalPerformsAsNonReciprocal_iff_exists_eq_maxNonReciprocalMetric`), together with
     existence of an optimal non-reciprocal RIS for any continuous metric $f$
     (`exists_isOptimalNonReciprocal_of_continuous`).
   - **Lemma 1 (, Equation (6))**: For $\mathbf{X}, \mathbf{Y} \in
     \mathbb{C}^{M \times K}$, there exists $\mathbf{\Theta} \in \mathcal{U}$ with
     $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and only if
     $\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$
     (`exists_mem_nonReciprocalRIS_mul_eq_iff`, recalling
     `TauCeti.conjTranspose_mul_self_eq_iff_exists_unitary_mul`), plus the single-vector ($K = 1$)
     inner-product and Euclidean-norm specializations (`exists_mem_nonReciprocalRIS_mulVec_eq_iff`,
     `exists_mem_nonReciprocalRIS_mulVec_eq_iff_norm_eq`) and the orthogonal-column specialization
     (`exists_mem_nonReciprocalRIS_mul_eq_of_orthogonal_cols_iff`).
   - **Lemma 2 (, Equations (16a)–(16b))**: For $\mathbf{X}, \mathbf{Y} \in
     \mathbb{C}^{M \times K}$, there exists $\mathbf{\Theta} \in \mathcal{S}$ with
     $\mathbf{\Theta} \mathbf{X} = \mathbf{Y}$ if and only if
     $\mathbf{X}^H \mathbf{X} = \mathbf{Y}^H \mathbf{Y}$ and
     $\mathbf{X}^T \mathbf{Y} = (\mathbf{X}^T \mathbf{Y})^T$
     (`exists_mem_reciprocalRIS_mul_eq_iff`), plus the single-vector ($K = 1$) inner-product and
     Euclidean-norm specializations (`exists_mem_reciprocalRIS_mulVec_eq_iff`,
     `exists_mem_reciprocalRIS_mulVec_eq_iff_norm_eq`) and a $2 \times 2$ orthonormal-column
     witness showing that a unitary map in $\mathcal{U}$ need not admit a symmetric unitary
     realization in $\mathcal{S}$ (`exists_orthogonal_cols_nonReciprocal_not_reciprocal`).

3. **Section III — A Necessary and Sufficient Condition**:
   - The $N_T \times N_T$ transmitter-RIS-transmitter round-trip channel
     $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T$ (Figure 1(b), `roundTripChannel`).
   - **Theorem 1**: Reciprocal RIS performs as non-reciprocal RIS if and only
     if there exists an optimal non-reciprocal RIS $\mathbf{\Theta}^\star \in \mathcal{U}$ for which
     $\mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T$ is symmetric
     (`reciprocalPerformsAsNonReciprocal_iff`), along with the receiver-side dual involving
     $\mathbf{H}_R \mathbf{\Theta}^\star \mathbf{H}_R^T$
     (`reciprocalPerformsAsNonReciprocalRx_iff`) and the end-to-end channel equivalence
     (`endToEnd_reciprocalPerformsAsNonReciprocal_iff`).
   - **Corollary 1**: If $\mathrm{rank}(\mathbf{H}_T) = 1$, then
     $\mathbf{H}_T = \mathbf{a} \mathbf{b}^T$ (`exists_eq_vecMulVec_of_rank_eq_one`),
     $\mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T = (\mathbf{a}^T \mathbf{\Theta} \mathbf{a})
     \mathbf{b} \mathbf{b}^T$ is symmetric for all $\mathbf{\Theta}$
     (`vecMulVec_transpose_mul_mul_eq_smul_vecMulVec`, `roundTripChannel_isSymm_of_rank_eq_one`),
     and reciprocal RIS performs as non-reciprocal RIS
     (`reciprocalPerformsAsNonReciprocal_of_rank_eq_one`,
     `reciprocalPerformsAsNonReciprocal_of_rank_eq_one_of_continuous`,
     `image_reciprocalRIS_mul_eq_of_rank_eq_one`,
     `sSup_image_reciprocalRIS_eq_of_rank_eq_one`), together with single-antenna ($N_T \le 1$ and
     $N_R \le 1$), receiver-side rank-one, and end-to-end SISO/SIMO/MISO specializations
     (`reciprocalPerformsAsNonReciprocal_of_single_tx_antenna`,
     `reciprocalPerformsAsNonReciprocalRx_of_rank_eq_one`,
     `reciprocalPerformsAsNonReciprocalRx_of_single_rx_antenna`,
     `endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_eq_one_or`,
     `endToEnd_reciprocalPerformsAsNonReciprocal_of_single_antenna_or`).

4. **Section IV — A Necessary and Sufficient Condition in the Presence of Precoding**:
   - The $K \times K$ stream round-trip channel
     $\mathbf{F}^T \mathbf{H}_T^T \mathbf{\Theta} \mathbf{H}_T \mathbf{F}$ (Figure 1(c),
     `streamRoundTripChannel`).
   - **Definition 2 (, Equation (25))**: Performance equivalence in the
     presence of a feasible precoder set $\mathcal{F} \subseteq \mathbb{C}^{N_T \times K}$
     (`IsOptimalNonReciprocalPrecoding`, `ReciprocalPerformsAsNonReciprocalPrecoding`,
     `maxNonReciprocalPrecodingMetric`, `reciprocalPerformsAsNonReciprocalPrecoding_iff_exists_eq_max`,
     `exists_isOptimalNonReciprocalPrecoding_of_continuous`).
   - **Theorem 2**: Reciprocal RIS performs as non-reciprocal RIS in the
     presence of precoding if and only if there exists an optimal pair
     $(\mathbf{\Theta}^\star, \mathbf{F}^\star) \in \mathcal{U} \times \mathcal{F}$ for which
     $\mathbf{F}^{\star T} \mathbf{H}_T^T \mathbf{\Theta}^\star \mathbf{H}_T \mathbf{F}^\star$ is
     symmetric (`reciprocalPerformsAsNonReciprocalPrecoding_iff`), together with the receiver
     combiner dual (`reciprocalPerformsAsNonReciprocalCombiner_iff`) and non-degenerate witnesses
     showing that stream-level symmetry is strictly weaker than antenna-level symmetry
     (`streamRoundTripChannel_isSymm_of_roundTripChannel_isSymm`,
     `exists_streamRoundTrip_isSymm_not_roundTrip_isSymm`,
     `exists_ris_streamRoundTrip_isSymm_not_roundTrip_isSymm`).
   - **Corollary 2**: If single-stream transmission ($K = 1$, or an optimal
     precoder $\mathbf{F}^\star$ with $\mathrm{rank}(\mathbf{F}^\star) \le 1$ in a multi-stream
     system) is optimal with non-reciprocal RIS, then reciprocal RIS performs as non-reciprocal RIS
     (`reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream`,
     `reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream_of_continuous`,
     `reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one`,
     `reciprocalPerformsAsNonReciprocalCombiner_of_single_stream`).

5. **Section V — Conclusion and Strict Performance Gap**:
   - Concrete two-element, two-antenna ($M = N_T = 2$) witnesses (both without precoding and with
     $K = 2$ precoded streams) with continuous directional metrics and a full-rank channel for
     which optimal performance requires breaking round-trip channel symmetry and non-reciprocal RIS
     strictly outperforms reciprocal RIS
     (`exists_continuous_not_reciprocalPerformsAsNonReciprocal`,
     `exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section I (Equations (1)–(4), Fig. 1(a)) | `Papers.arxiv_2610_30896.ScatteringMatrices` | `risChannel`, `diagonalPhaseMatrix`, `diagonalRIS`, `nonReciprocalRIS`, `reciprocalRIS`, `diagonalRIS_subset_reciprocalRIS`, `reciprocalRIS_subset_nonReciprocalRIS` |
| Section II (Definition 1, Lemma 1, Lemma 2) | `Papers.arxiv_2610_30896.ScatteringMatrices` | `IsOptimalNonReciprocal`, `ReciprocalPerformsAsNonReciprocal`, `maxNonReciprocalMetric`, `exists_isOptimalNonReciprocal_of_continuous`, `exists_mem_nonReciprocalRIS_mul_eq_iff`, `exists_mem_reciprocalRIS_mul_eq_iff`, `exists_orthogonal_cols_nonReciprocal_not_reciprocal` |
| Section III (Fig. 1(b), Theorem 1, Corollary 1) | `Papers.arxiv_2610_30896.OptimalityConditions` | `roundTripChannel`, `reciprocalPerformsAsNonReciprocal_iff`, `reciprocalPerformsAsNonReciprocalRx_iff`, `endToEnd_reciprocalPerformsAsNonReciprocal_iff`, `exists_eq_vecMulVec_of_rank_eq_one`, `vecMulVec_transpose_mul_mul_eq_smul_vecMulVec`, `reciprocalPerformsAsNonReciprocal_of_rank_eq_one`, `endToEnd_reciprocalPerformsAsNonReciprocal_of_rank_eq_one_or` |
| Section IV (Fig. 1(c), Definition 2, Theorem 2, Corollary 2) | `Papers.arxiv_2610_30896.Precoding` | `streamRoundTripChannel`, `IsOptimalNonReciprocalPrecoding`, `ReciprocalPerformsAsNonReciprocalPrecoding`, `reciprocalPerformsAsNonReciprocalPrecoding_iff`, `reciprocalPerformsAsNonReciprocalCombiner_iff`, `reciprocalPerformsAsNonReciprocalPrecoding_of_single_stream`, `reciprocalPerformsAsNonReciprocalPrecoding_of_rank_le_one` |
| Section V (Full-duplex / multi-stream separation) | `Papers.arxiv_2610_30896.Precoding` | `exists_continuous_not_reciprocalPerformsAsNonReciprocal`, `exists_continuous_not_reciprocalPerformsAsNonReciprocalPrecoding` |
| Umbrella export | `Papers.arxiv_2610_30896` | Re-exports `ScatteringMatrices`, `OptimalityConditions`, and `Precoding` |
