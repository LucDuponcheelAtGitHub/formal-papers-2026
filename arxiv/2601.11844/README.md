# Necessity of Cooperative Transmissions for Wireless MapReduce (`arXiv:2601.11844v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of **Yue Bi and Michèle Wigger**, *"Necessity of Cooperative Transmissions for Wireless MapReduce"*, `arXiv:2601.11844v1` (`isit2026_ver7.tex`), proved **100% under standard Lean axioms** with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Necessity of Cooperative Transmissions for Wireless MapReduce*
- **Author(s)**: Yue Bi, Michèle Wigger
- **Copyright**: Copyright © 2026 Yue Bi, Michèle Wigger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11844 (`arXiv:2601.11844v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Main Results

All declarations live in `namespace Papers.arxiv_2601_11844`. Every compiled mathematical definition, algorithm, lemma, theorem, and corollary in `isit2026_ver7.tex` (`arXiv:2601.11844v1`) is formalized and verified under standard Lean axioms:

| Source Item (`isit2026_ver7.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Section II system model, bounded fading, AWGN channel, combinatorial file assignment, operational NDT $\Delta^*(\mathsf{r})$ & $\Delta(\mathsf{r})$ | `IsBoundedFadingLaw`, `isBoundedFadingLaw_uniformMeasure`, `channelOutput`, `combinatorialFileAssignment`, `computationLoad_combinatorialFileAssignment`, `MapReduceShuffleCode`, `IsAchievableNDT`, `optimalNDT`, `IsAchievableCombinatorialNDT`, `combinatorialNDT` | [Defs.lean](Papers/arxiv_2601_11844/Defs.lean) |
| Section II-A & Section V cooperative & non-cooperative sub-IVA channel models, $\mathrm{SDoF}(\mathsf{r})$, $\mathrm{SDoF}_{\mathrm{nc}}(\mathsf{r})$, closed-form bounds | `CoopBlockCode`, `IsAchievableCoopRateTuple`, `sdof`, `NonCoopSubIvaCode`, `IsAchievableNonCoopRateTuple`, `nonCoopSDoF`, `NonCoopMapReduceShuffleCode`, `IsAchievableNonCoopNDT`, `nonCoopCombinatorialNDT`, `achievableNDTBound`, `nonCoopConverseNDTBound` | [CoopChannelDefs.lean](Papers/arxiv_2601_11844/CoopChannelDefs.lean) |
| Lemma 1 (Eq. (11)): $\Delta(\mathsf{r}) = (1 - \mathsf{r}/\mathsf{K}) / \mathrm{SDoF}(\mathsf{r})$ for $1 \le \mathsf{r} < \mathsf{K}$ (and $\Delta(\mathsf{K}) = \mathrm{SDoF}(\mathsf{K}) = 0$) | `quarter_le_sdof`, `pos_sdof`, `combinatorialNDT_le_div_of_le_sdof`, `div_le_combinatorialNDT_of_sdof_le`, `combinatorialNDT_eq_div_sdof`, `sdof_self_eq_zero`, `combinatorialNDT_self_eq_zero` | [ChannelBasics.lean](Papers/arxiv_2601_11844/ChannelBasics.lean), [PointToPointSDoF.lean](Papers/arxiv_2601_11844/PointToPointSDoF.lean), [CooperativeBridge.lean](Papers/arxiv_2601_11844/CooperativeBridge.lean), [CooperativeBounds.lean](Papers/arxiv_2601_11844/CooperativeBounds.lean) |
| Theorem 1 (Eq. (12)): IA & ZF achievable NDT upper bound for $5 \le \mathsf{K} \le 15$, $\mathsf{r} = \lfloor (\mathsf{K}-1)/2 \rfloor$ | `combinatorialNDT_le_achievableNDTBound`, `optimalNDT_le_achievableNDTBound` | [IAAchievability.lean](Papers/arxiv_2601_11844/IAAchievability.lean) |
| Section IV-A Algorithm 1, Table I, Table II, column/interference counts | `precodingPairs`, `tableI_K6_eq`, `tableII_K5_eq`, `card_precodingPairs_col`, `card_precodingPairs` | [PrecodingAssignment.lean](Papers/arxiv_2601_11844/PrecodingAssignment.lean) |
| Section IV-B & IV-C cofactor zero-forcing & post-ZF effective channel polynomials | `zfVecPoly`, `effectiveChannelRawPoly_eq_mul_det`, `effectiveChannelRawPoly_eq_zero_of_mem_zfNodeSet`, `algebraicIndependent_effectiveChannelPoly_of_canonical` | [PrecodingScheme.lean](Papers/arxiv_2601_11844/PrecodingScheme.lean) |
| Section IV-C analytical algebraic independence for $\mathsf{K} = 5, \mathsf{r} = 2$ | `algebraicIndependent_effectiveChannelPoly_K5`, `eq_sd_sign_discrepancy_K5` | [JacobianK5.lean](Papers/arxiv_2601_11844/JacobianK5.lean) |
| Section IV-B algebraic independence of post-ZF effective channels for $5 \le \mathsf{K} \le 15$ | `algebraicIndependent_effectiveChannelPoly_over`, `algebraicIndependent_effectiveChannelPoly` | [JacobianHigherK.lean](Papers/arxiv_2601_11844/JacobianHigherK.lean) |
| Section IV-B Cadambe–Jafar IA alignment, almost-sure receiver invertibility, QAM quantization & block DMC coding bridge | `rxColPoly`, `linearIndependent_rxColPoly`, `prod_det_rxSquareMatrixPoly_ne_zero`, `ae_rxMatrixEval_det_ne_zero`, `le_infoCapacity_iaDiscreteChannel`, `iaCoopBlockCode_satisfiesPower`, `iaCoopBlockCode_errorProb_le`, `tendsto_iaRateRatio`, `schemeSDoF_le_sdof` | [IAReceiverPoly.lean](Papers/arxiv_2601_11844/IAReceiverPoly.lean), [IAReceiverMatrix.lean](Papers/arxiv_2601_11844/IAReceiverMatrix.lean), [IAConstellation.lean](Papers/arxiv_2601_11844/IAConstellation.lean), [IACodingBridge.lean](Papers/arxiv_2601_11844/IACodingBridge.lean), [IAAchievability.lean](Papers/arxiv_2601_11844/IAAchievability.lean) |
| Lemma 2 (Eq. (32), `isit2026_ver7.tex:779–803`): subsystem non-cooperative high-SNR DoF bound $\le 1$ | `channelMutualInfo_prod_noise_shear_trunc_le`, `sum_subsysSubIvaSet_log_le`, `sum_subsysSubIvaSet_rate_le`, `limsup_sum_subsysSubIvaSet_le_one`, `limsup_sum_cyclicSubsysSubIvaSet_le_one` | [ConverseNoiseAlign.lean](Papers/arxiv_2601_11844/ConverseNoiseAlign.lean), [ConverseNoiseTrunc.lean](Papers/arxiv_2601_11844/ConverseNoiseTrunc.lean), [ConverseBlockBound.lean](Papers/arxiv_2601_11844/ConverseBlockBound.lean), [Converse.lean](Papers/arxiv_2601_11844/Converse.lean) |
| Theorem 2 (Eq. (13)): non-cooperative sub-IVA $\mathrm{SDoF}_{\mathrm{nc}}$ upper bound & NDT lower bound ($2 \le \mathsf{K}$, $1 \le \mathsf{r} \le \mathsf{K}$) | `sum_perm_subsysSubIvaSet_eq`, `fixed_cycle_multiplicity_not_uniform_K5_r2`, `nonCoopSDoF_le`, `nonCoopCombinatorialNDT_ge` | [ConverseCombinatorics.lean](Papers/arxiv_2601_11844/ConverseCombinatorics.lean), [Converse.lean](Papers/arxiv_2601_11844/Converse.lean) |
| Corollary 1 (Eq. (12) < Eq. (13)): strict suboptimality of non-cooperative transmissions for $\mathsf{K} \ge 5$ | `achievableNDTBound_lt_nonCoopConverseNDTBound`, `nonCoopConverseNDTBound_of_odd_halfLoad`, `oddKSimplifiedErratum_lt_achievableNDTBound` | [CooperativeBounds.lean](Papers/arxiv_2601_11844/CooperativeBounds.lean) |

*Note on source plots*: Figure 1 (`isit2026_ver7.tex:276–304`) is a numerical comparison plot generated from `.dat` tables (`figures/delta_*.dat`) illustrating Theorem 1 and Corollary 1 (`achievableNDTBound_lt_nonCoopConverseNDTBound`). No mathematical definitions or claims reside in figures.

## Source Notes & Minor Proof Repairs

Every compiled theorem, lemma, and corollary statement holds verbatim. Three minor algebraic/combinatorial slips in the intermediate proof prose of `arXiv:2601.11844v1` were identified, proved with explicit counterexamples, and repaired cleanly in Lean; see [Formalization Notes](#formalization-notes) for details.

## Build & Verification

To compile the full package:

```bash
lake build
```

## Formalization Notes

### Source Notes and Proof Repairs (`arXiv:2601.11844v1`)

All compiled theorem, lemma, and corollary statements in **Yue Bi and Michèle Wigger**, *"Necessity of Cooperative Transmissions for Wireless MapReduce"* (`arXiv:2601.11844v1`, `isit2026_ver7.tex`), hold as stated and are proved in Lean 4 under standard Lean axioms. Three minor intermediate proof discrepancies in the source LaTeX were verified with explicit Lean counterexamples and repaired in the proofs:

1. **Section III, Proof of Corollary 1 (`isit2026_ver7.tex:343–346`)**:
   - **Discrepancy**: When $\mathsf{K}$ is odd and $\mathsf{r} = \lfloor (\mathsf{K} - 1) / 2 \rfloor = (\mathsf{K} - 1) / 2$, substituting into Eq. (13) yields
     $$\Delta_{\mathrm{nc}}(\mathsf{r}) \ge \frac{1}{\mathsf{K}}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right) \cdot \frac{(\mathsf{K}-2)\mathsf{r} + \mathsf{K} - 1}{\mathsf{r}(\mathsf{K}-1)} = \frac{1}{\mathsf{K}}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right) \cdot \frac{\mathsf{K}}{\mathsf{K}-1} = \frac{1}{\mathsf{K}-1}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right).$$
     Line 344 prints $\frac{1}{\mathsf{K}(\mathsf{K}-1)}\left(1 - \frac{\mathsf{r}}{\mathsf{K}}\right)$ (retaining a spurious factor of $\frac{1}{\mathsf{K}}$), which is strictly *smaller* than the achievable cooperative bound Eq. (12) for all odd $\mathsf{K} \ge 3$.
   - **Lean verification & repair**: Proved in [CooperativeBounds.lean](Papers/arxiv_2601_11844/CooperativeBounds.lean):
     - `nonCoopConverseNDTBound_of_odd_halfLoad` establishes the exact odd-$\mathsf{K}$ evaluation of Eq. (13).
     - `oddKSimplifiedErratum_lt_achievableNDTBound` and `oddKSimplifiedErratum_lt_nonCoopConverseNDTBound` verify the inequality direction for the printed line 344 expression.
     - `achievableNDTBound_lt_nonCoopConverseNDTBound` proves Corollary 1 directly from the exact formula Eq. (13) for all $\mathsf{K} \ge 5$.

2. **Section IV-C, Analytical Jacobian Proof for $\mathsf{K} = 5, \mathsf{r} = 2$ (`isit2026_ver7.tex:692–700, 749–755`)**:
   - **Discrepancy**: Under the $2 \times 2$ minor sign convention (`isit2026_ver7.tex:551–556`, $\mu_{(i,p'),(p_1,p_2)} = h_{i,p_1} h_{p',p_2} - h_{i,p_2} h_{p',p_1}$ for $p_1 < p_2$) with $\mathbf{s} = \mathbf{1}$ and $[h_{5,1}, \dots, h_{5,4}] = \mathbf{1}$, Eqs. (27)–(30) (lines 750–753) cyclically permute the four interference-pivot denominators $(h_{23}-h_{24},\, h_{31}-h_{34},\, h_{41}-h_{42},\, h_{12}-h_{13})$ across the four rows of $\mathbf{J}_{22}$ in Eq. (24) (lines 694–698). Moreover, making all four superdiagonal entries of $\mathbf{J}_{22}$ vanish at $\mathbf{s} = \mathbf{1}, h_{5,\cdot} = \mathbf{1}$ while keeping all $12$ interference pivots nonzero forces $\mathbf{h}_1 = (h_{12}, h_{23}, h_{34}, h_{41}) = \mathbf{0}$ rather than leaving those variables free.
   - **Lean verification & repair**: Proved in [JacobianK5.lean](Papers/arxiv_2601_11844/JacobianK5.lean):
     - `eq_sd_sign_discrepancy_K5` proves that vanishing of the four superdiagonal entries of $\mathbf{J}_{22}$ (with nonzero interference pivots at $\mathbf{s} = \mathbf{1}, h_{5,\cdot} = \mathbf{1}$) necessitates $\mathbf{h}_1 = \mathbf{0}$, and exhibits an admissible rational realization `vSdK5` in $[0, 1] \subseteq [-1, 1]$ satisfying Eqs. (27)–(30) with all $12$ interference pivots nonzero where the four superdiagonal entries of $\mathbf{J}_{22}$ equal `(5/9, 9/35, -13/30, -19/35)`.
     - `algebraicIndependent_effectiveChannelPoly_K5` proves algebraic independence for $\mathsf{K} = 5$ analytically via the admissible realization `vK5Rat` in $[0, 1] \subseteq [-1, 1]$ (setting $\mathbf{h}_1 = \mathbf{0}$), which makes $\mathbf{J}_{22}$ strictly diagonal with entries `(-1/3, 1/4, -1/5, -1/2)` and yields a nonvanishing $24 \times 24$ block-triangular Schur-complement determinant.

3. **Section V, Proof of Theorem 2 (`isit2026_ver7.tex:950–958`)**:
   - **Discrepancy**: Line 951 asserts that summing the subsystem bound in Lemma 2 over the $\mathsf{K}(\mathsf{K}-1)$ ordered pairs $(t, j)$ with $t \neq j$ causes every sub-IVA rate $R_a$ ($a \in \mathcal{V}_{\mathrm{total}}$) to appear the same number of times. Because the cyclic transmitter-side step sets $\mathcal{V}^{\mathrm{Tx}, i}$ depend on the cyclic distance from $j$ to $t$ modulo $\mathsf{K} - 1$, different sub-IVAs appear with unequal multiplicities across the $\mathsf{K}(\mathsf{K}-1)$ cyclic subsystems (e.g., multiplicities $6$, $5$, and $4$ for $\mathsf{K} = 5, \mathsf{r} = 2$).
   - **Lean verification & repair**: Proved in [ConverseCombinatorics.lean](Papers/arxiv_2601_11844/ConverseCombinatorics.lean) and [Converse.lean](Papers/arxiv_2601_11844/Converse.lean):
     - `fixed_cycle_multiplicity_not_uniform_K5_r2` exhibits three explicit sub-IVAs in $\mathcal{V}_{\mathrm{total}}$ for $\mathsf{K} = 5, \mathsf{r} = 2$ whose cyclic subsystem appearance counts are $6$, $5$, and $4$.
     - `sum_perm_subsysSubIvaSet_eq` averages Lemma 2 over all $\mathsf{K}!$ vertex permutations $\sigma \in \mathfrak{S}_{\mathsf{K}}$ instead of the $\mathsf{K}(\mathsf{K}-1)$ cyclic subsystems, giving exact uniform multiplicity $\frac{\mathsf{K}! |\mathcal{V}|}{|\mathcal{V}_{\mathrm{total}}|}$ and yielding `nonCoopSDoF_le` and `nonCoopCombinatorialNDT_ge` (Eq. (13)).

### Modeling & Domain Clarifications

- **Continuous bounded fading (`IsBoundedFadingLaw`, Section II, `isit2026_ver7.tex:166`)**:
  `IsBoundedFadingLaw H_max μ` formalizes a continuous probability measure supported on $[-\mathsf{H}_{\max}, \mathsf{H}_{\max}]$ directly via `IsProbabilityMeasure μ`, `μ (Set.Icc (-(H_max : ℝ)) H_max)ᶜ = 0`, and `NullSingletonClass μ` (atomlessness), with no bounded Lebesgue density assumption. In Lemma 2 (`channelMutualInfo_prod_noise_shear_trunc_le` in [ConverseNoiseTrunc.lean](Papers/arxiv_2601_11844/ConverseNoiseTrunc.lean) and `sum_subsysSubIvaSet_log_le` in [ConverseBlockBound.lean](Papers/arxiv_2601_11844/ConverseBlockBound.lean)), the proof truncates the zero-forcing shear cancellation to $|H_{j,t}| > \delta$ for arbitrary $\delta > 0$ and sends $\delta \to 0^+$ via `NullSingletonClass` (`exists_delta_complexFading_norm_le_lt`), avoiding any integrability assumption on $\log(1 / |H_{j,t}|^2)$.
- **$\mathrm{SDoF}$ limit formulation and Lemma 1 / Theorem 2 domain (`isit2026_ver7.tex:235–249, 319–328`)**:
  - `sdof` is defined using `Filter.limsup` as $\mathsf{P} \to \infty$ (without requiring an unstated limit-existence hypothesis on the supremum ratio).
  - For all $1 \le \mathsf{r} < \mathsf{K}$, `quarter_le_sdof` and `pos_sdof` ([PointToPointSDoF.lean](Papers/arxiv_2601_11844/PointToPointSDoF.lean)) prove $\frac{1}{4} \le \mathrm{SDoF}(\mathsf{r})$ unconditionally under `IsBoundedFadingLaw H_max μ`, so `combinatorialNDT_eq_div_sdof` ([CooperativeBounds.lean](Papers/arxiv_2601_11844/CooperativeBounds.lean)) assumes only `1 ≤ r < K` without a `0 < sdof K r μ` hypothesis.
  - At the degenerate case $\mathsf{r} = \mathsf{K}$, every node already stores all files, so $\Delta(\mathsf{K}) = 0$ and $\mathrm{SDoF}(\mathsf{K}) = 0$ (`combinatorialNDT_self_eq_zero`, `sdof_self_eq_zero` in [ChannelBasics.lean](Papers/arxiv_2601_11844/ChannelBasics.lean)); `combinatorialNDT_eq_div_sdof` keeps `r < K` solely as a totalization guard against $0 / 0$ division in $\mathbb{R}$. Theorem 2 (`nonCoopSDoF_le` and `nonCoopCombinatorialNDT_ge` in [Converse.lean](Papers/arxiv_2601_11844/Converse.lean)) holds across the full range $2 \le \mathsf{K}$ and $1 \le \mathsf{r} \le \mathsf{K}$, including $\mathsf{K} = 2, \mathsf{r} = 1$ and $\mathsf{r} = \mathsf{K}$.
