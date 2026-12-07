# Image Encryption via Data-Identified Discrete Chaotic Maps (`arXiv:2605.21118`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical models, cryptographic encryption/decryption
algorithms, and theoretical security benchmarks in *Image Encryption via Data-Identified Discrete
Chaotic Maps* (`arXiv:2605.21118`), proved entirely under standard Lean axioms.

## Source & Attribution

- **Title**: *Image Encryption via Data-Identified Discrete Chaotic Maps*
- **Author(s)**: Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang, Li Zhang
- **Copyright**: Copyright © 2026 Wenyuan Li, Xiao-Yun Wang, Zhigang Zhu, Xiaofeng Zhang, Li Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21118 (`arXiv:2605.21118v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formal mathematical definitions, algorithmic specifications, algebraic identities, lossless
decryption proofs, and theoretical statistical benchmarks presented in `main.tex` of `arXiv:2605.21118`
(Sections 2–5, Eqs. 1–26 and Tables 1 and 9) are formalized under standard Lean axioms in
`namespace Papers.arxiv_2605_21118`. Empirical numerical simulation tables and figures
(Sections 3.2–3.4 and 5.2–5.8 experimental runs on the `256 × 256` Moon surface image) are
experimental evaluations rather than deductive theorems and are outside the scope of formal proof.
Verified statement discrepancies in printed Eqs. (15)–(16) and the single-pixel propagation remark
in Section 4.4 are documented with compiling counterexamples and sharp repairs in
[Formalization Notes](#formalization-notes) below.

## Modules & Source Correspondence

| Module | Source sections / equations (`main.tex`) | Key Lean declarations (`Papers.arxiv_2605_21118.*`) |
| :--- | :--- | :--- |
| `ChaoticMaps.lean` | §2.1 Eq. (1) (`L88-95`), §3.1–3.2 Eq. (6) (`L135-149`), §4.2 Eq. (10) (`L257-274`), §5.8 Table 9 (`L634-649`) | `henonMap`, `stdHenonMap`, `henonMapEquiv`, `henonFixedPoint_iff`, `logistic3DMap`, `loziMap`, `stdLoziMap`, `loziMapEquiv`, `discreteOrbit`, `seqLength`, `seqLength_ge_two_round`, `rowChaoticSeq`, `colChaoticSeq`, `diffusionChaoticSeq`, `stdHenonMap_training_step`, `stdHenonMap_key_step`, `stdLoziMap_key_step` |
| `SindyPI.lean` | §2.2 Eqs. (3)–(5) (`L110-126`), §3.2 Table 1 (`L141-172`), §3.3 Eq. (7) (`L178-184`), §5.8 Table 9 (`L634-649`) | `IsImplicitRelation`, `IsExplicitRelation`, `exists_explicit_iff_exists_implicit_nonzero`, `l0Norm`, `sindyPIResidualNorm`, `sindyPILoss`, `sindyPILoss_le_of_isExplicitRelation_of_l0_le`, `unique_explicitRelation_of_injective`, `hardThreshold`, `l0Norm_hardThreshold_le`, `paramError`, `paramError_eq_sqrt_sum`, `paramError_sq_support_split`, `henon_sindyPI_x_exact`, `henon_sindyPI_y_exact`, `stdHenon_hardThreshold_stable`, `stdHenon_training_unique_recovery`, `lozi_sindyPI_x_exact`, `lozi_sindyPI_y_exact`, `logistic3D_sindyPI_exact` |
| `Encryption.lean` | §4.1–4.5 Eqs. (9)–(17) (`L246-326`), §5 (`L330`), §5.1 (`L359-361`), §5.7 (`L606-619`) | `GrayImage`, `ChaoticMapSystem`, `quantizeNat`, `quantizeByte`, `quantizeNat_lt_256`, `quantizeByte_surjective`, `sortPerm`, `monotone_comp_sortPerm`, `scrambleImage`, `descrambleImage`, `descrambleImage_apply_perm`, `scrambleEquiv`, `forwardDiffuse`, `backwardDiffuse`, `forwardDediffuse`, `backwardDediffuse`, `twoRoundDiffuse`, `multiRoundDiffuse`, `encryptMultiRound`, `decryptMultiRound`, `decryptMultiRound_encryptMultiRound`, `encryptMultiRound_decryptMultiRound`, `chaoticEncScheme`, `implicitKeyEncScheme`, `keySpace_approx_two_pow_100`, `not_perfectlySecret_of_keySpace_lt`, `otpDiffuseEncScheme_perfectlySecret`, `literalForwardDediffuse_error_second`, `literalBackwardDediffuse_error_penultimate`, `twoRoundDiffuse_single_pixel_diff`, `twoRoundDiffuse_full_avalanche_of_lt_256`, `twoRoundDiffuse_cancellation_at_256`, `implicitKey_henon_perturbation_diverges`, `implicitKey_wrong_map_2x2_decryption_fails` |
| `SecurityMetrics.lean` | §5.2 Eqs. (18)–(20) (`L390-413`), §5.3 Eq. (21) (`L459-464`), §5.4 Eqs. (22)–(25) (`L485-496`), §5.5 Eq. (26) (`L560-568`) | `npcr`, `uaci`, `npcr_le_100`, `uaci_le_npcr`, `npcr_eq_zero_iff`, `uaci_eq_zero_iff`, `expected_npcrGen`, `expected_uaciGen`, `expected_npcr_256`, `expected_npcr_256_approx`, `expected_uaci_256`, `expected_uaci_256_approx`, `observedCount`, `histogramPMF`, `expectedFreq`, `chiSquareStat`, `chiSquareStat_eq_mul_pmfChiSquare`, `chiSquareStat_eq_zero_iff`, `dist_histogramPMF_uniform_le_sqrt_chiSquare`, `sampleMean`, `sampleVar`, `sampleCov`, `pearsonCorr`, `abs_pearsonCorr_le_one`, `pearsonCorr_self`, `imageEntropy`, `imageEntropy_eq_neg_sum_logb`, `imageEntropy_le_eight`, `pmf_entropy_eq_eight_iff`, `imageEntropy_eq_eight_iff`, `histogramPMF_scrambleImage`, `chiSquareStat_scrambleImage`, `imageEntropy_scrambleImage`, `uniformPattern16_optimal_metrics` |

### Upstream Library Reuse

- `Cslib.Crypto.Protocols.PerfectSecrecy.Encryption` & `Cslib.Crypto.Protocols.PerfectSecrecy.Basic` (`EncScheme`, `EncScheme.ofPure`, `EncScheme.PerfectlySecret`, `EncScheme.perfectlySecret_iff_ciphertextIndist`, `EncScheme.perfectlySecret_keySpace_ge`): used to package the chaotic and implicit-key ciphers, prove the finite key-space obstruction, and establish perfect secrecy for the one-time-pad keystream variant.
- `Cslib.Probability.PMF` & `Cslib.Probability.StatisticalDistance` (`PMF.uniformOfFintype`, `PMF.uniformOfFintype_prod`, `PMF.uniformOfFintype_map_equiv`, `PMF.instMetricSpace`): used for empirical image histograms, scrambling invariance, and uniform-image expectations.
- `CslibFrontier.Probability.ChiSquare` (`PMF.chiSquare`, `PMF.chiSquare_eq_sum`, `PMF.chiSquare_eq_zero_iff`, `PMF.dist_le_sqrt_chiSquare_div_two`): directly bridged to the histogram chi-square statistic (Eq. 21).
- `CslibFrontier.Probability.Entropy` (`PMF.entropy`, `PMF.entropy_eq_sum`, `PMF.entropy_le_log_card`, `PMF.entropy_uniform`): directly defines the base-2 image information entropy in bits (Eq. 26).
- `CslibFrontier.Probability.PMF.Expect` & `CslibFrontier.Probability.PMF.Uniform` (`PMF.sum_map_mul`, `PMF.toReal_uniformOfFintype_map_apply`, `PMF.uniformOfFintype_prod_map_fst`): used to derive the exact theoretical expected NPCR and UACI values (Eq. 20).
- `Mathlib`: `Tuple.sort` / `Tuple.monotone_sort`, `ZMod 256`, `Matrix`, `EuclideanSpace`, `finProdFinEquiv`, `Int.fract`, `Real.logb`, `Real.negMulLog`, and `Finset.sum_mul_sq_le_sq_mul_sq`.

## Formalization Notes

1. **De-diffusion recurrences in Section 4.5 (Eqs. 15–16, `main.tex:314, 319`, `arXiv:2605.21118`)**:
   In Section 4.4, forward diffusion (Eq. 13, `main.tex:295`) computes
   $t_1(i) = (p(i) + q_1(i) + t_1(i-1)) \pmod{256}$ with $t_1(0) = 0$, and backward diffusion
   (Eq. 14, `main.tex:302`) computes $c(i) = t_2(i) = (t_1(i) + q_2(i) + c(i+1)) \pmod{256}$ with
   $c(P+1) = 0$. In Section 4.5, the printed decryption recurrences write
   $t_1(i) = (c(i) - q_2(i) - t_1(i+1)) \pmod{256}$ (Eq. 15, `main.tex:314`) and
   $p(i) = (t_1(i) - q_1(i) - p(i-1)) \pmod{256}$ (Eq. 16, `main.tex:319`, accompanied by
   "Computing backward, $p(0)=0$" on `main.tex:322`), which subtract the newly reconstructed
   output values rather than the adjacent input values $c(i+1)$ and $t_1(i-1)$.
   - **Verified discrepancy**: Under standard Lean axioms,
     `Papers.arxiv_2605_21118.literalBackwardDediffuse_error_penultimate` proves that for every
     $P \ge 2$, literal Eq. (15) overshoots $t_1(P-2)$ by $q_2(P-1) \pmod{256}$, and
     `Papers.arxiv_2605_21118.literalForwardDediffuse_error_second` proves that literal Eq. (16)
     overshoots $p(1)$ by $q_1(0) \pmod{256}$. Concrete witnesses are proved in
     `Papers.arxiv_2605_21118.literalBackwardDediffuse_not_leftInverse`,
     `Papers.arxiv_2605_21118.literalForwardDediffuse_not_leftInverse`, and
     `Papers.arxiv_2605_21118.literalTwoRoundDediffuse_fails_zero_keystream`.
   - **Sharp repair**: Replacing $-t_1(i+1)$ by $-c(i+1)$ (with $c(P+1) = 0$) in Eq. (15) and
     $-p(i-1)$ by $-t_1(i-1)$ (with $t_1(0) = 0$, matching an in-place backward loop over the
     $t_1$ array) in Eq. (16) yields exact two-sided inverses
     (`Papers.arxiv_2605_21118.backwardDediffuse`, `Papers.arxiv_2605_21118.forwardDediffuse`)
     and lossless decryption for arbitrary image dimensions, chaotic maps, and $2r$ diffusion
     rounds (`Papers.arxiv_2605_21118.decryptMultiRound_encryptMultiRound`,
     `Papers.arxiv_2605_21118.encryptMultiRound_decryptMultiRound`).

2. **Single-pixel propagation in two-round additive diffusion (Section 4.4, `main.tex:286`, `arXiv:2605.21118`)**:
   Section 4.4 remarks that additive modulo-256 diffusion ensures that a single-bit change
   propagates to all pixels. `Papers.arxiv_2605_21118.twoRoundDiffuse_single_pixel_diff` proves
   the exact closed-form perturbation law: perturbing flattened pixel $k_0$ by $\delta \in \mathbb{Z}/256\mathbb{Z}$
   shifts two-round ciphertext pixel $i$ by $(P - \max(i, k_0))\delta \pmod{256}$, independently
   of the keystreams $q_1, q_2$. Consequently, every pixel changes when $P < 256$ and $\delta$ is
   a unit in $\mathbb{Z}/256\mathbb{Z}$ (such as an LSB flip $\delta = \pm 1$;
   `Papers.arxiv_2605_21118.twoRoundDiffuse_full_avalanche_of_lt_256`), whereas for $P \ge 256$
   exact cancellations occur whenever $256 \mid (P - \max(i, k_0))$, as witnessed at $P = 256$ by
   `Papers.arxiv_2605_21118.twoRoundDiffuse_cancellation_at_256`.

3. **STLSQ coefficient thresholding wording (Section 2.2 `main.tex:126` vs. Section 3.2 `main.tex:141`)**:
   Line 126 describes STLSQ as "retaining terms of $\boldsymbol{\xi}_j$ that are below a preset
   threshold $\lambda$", whereas line 141 specifies the standard STLSQ rule ("terms below this
   threshold are deemed insufficient to characterize the system's features and are discarded").
   `Papers.arxiv_2605_21118.hardThreshold` follows the standard thresholding definition of
   line 141, and `Papers.arxiv_2605_21118.stdHenon_hardThreshold_stable` verifies that all
   nonzero classical Hénon coefficients exceed $\lambda = 10^{-4}$ and are preserved.
