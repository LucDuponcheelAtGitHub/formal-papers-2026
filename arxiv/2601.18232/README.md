# Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis (`arXiv:2601.18232v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Junda Zhou and Pascal O. Vontobel, *"Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis"* ([arXiv:2601.18232](https://arxiv.org/abs/2601.18232), `arXiv:2601.18232v1`), verified under standard Lean axioms.

## Source & Attribution

- **Title:** Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis
- **Authors:** Junda Zhou, Pascal O. Vontobel
- **Source:** [https://arxiv.org/abs/2601.18232](https://arxiv.org/abs/2601.18232) (`arXiv:2601.18232v1`, 2026)
- **Original copyright & license:** Original paper copyright (c) 2026 the author(s), licensed under **CC BY 4.0** ([https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), full legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty disclaimer (§5):** The original work and this adapted formalization are provided "as is", without warranties of any kind.
- **Adaptation notice:** AI-authored Lean 4 formalization adapting the mathematical statements and proofs of `arXiv:2601.18232v1` into Lean 4 (`Papers.arxiv_2601_18232`); no endorsement by the original authors is implied.

## Modules

- [Papers/arxiv_2601_18232.lean](Papers/arxiv_2601_18232/) — Root module re-exporting all 14 package leaves.
- [Defs.lean](Papers/arxiv_2601_18232/Defs.lean) — Normal factor graph $\mathsf{N}(\boldsymbol{\theta})$, double-edge NFG $\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta}, \boldsymbol{\epsilon})$, partition sum identities (Sec. 2), cycle counts, cycle index $Z_n$, $\psi_n$, and $\Psi_n$ (Sec. 5).
- [DoubleCover.lean](Papers/arxiv_2601_18232/DoubleCover.lean) — Graph $M$-covers (`IsGraphCover`, `IsGraphMCover`), double covers of $\mathsf{N}$ and $\mathsf{N}_{\mathrm{DE}}$, Proposition 1 (`prop:double:cover:decomp`), NFG transform $\boldsymbol{\Phi}$ (App. E), valid configurations $\mathcal{C}(\widehat{\mathcal{N}}_2)$, and $n=5$ example.
- [PermPairCorrespondence.lean](Papers/arxiv_2601_18232/PermPairCorrespondence.lean) — Permutation-pair correspondence $h(\sigma_1, \sigma_2, \mathbf{b})$, $2^{c(\sigma_1\sigma_2^{-1})}$ fiber count, weighted summation identity over $\mathcal{C}(\widehat{\mathcal{N}}_2)$, and $g_{\mathrm{avg}}(\sigma_1, \sigma_2)$.
- [AllOneExact.lean](Papers/arxiv_2601_18232/AllOneExact.lean) — Appendix F pairing Lemma 21 (`hatConfigPairAvg_eq_zero_of_one_zero_diff`) and Theorem 5 (`thm:double:cover:allone`).
- [Asymptotics.lean](Papers/arxiv_2601_18232/Asymptotics.lean) — Cycle-index recurrence $n Z_n = \sum_{k=1}^n z_k Z_{n-k}$, rising-factorial coefficients `genChoose`, and exact finite-sum OGF convolution formulas for $\psi_n$ and $\Psi_n$.
- [AllOneAsymptotics.lean](Papers/arxiv_2601_18232/AllOneAsymptotics.lean) — Appendix G Lemmas 22–23 (general $(a, b, m)$ and half-integer cycle-index asymptotics, $O(n^{-4})$ relative error bound) and Corollary 6 (`cor:double:cover:allone`).
- [AsymptoticsComplex.lean](Papers/arxiv_2601_18232/AsymptoticsComplex.lean) — Appendix I Lemma 24 sharp repaired expansions (`psiFun_one_asymptotic_pos`, `psiFun_two_asymptotic_pos`, `psiFun_one_asymptotic_zero`, `psiFun_two_asymptotic_zero`), counterexamples to the sign typo and $c = 0$ boundary error, Corollary 9 ratio asymptotics, and Appendix J ratio asymptotics.
- [SectorDistribution.lean](Papers/arxiv_2601_18232/SectorDistribution.lean) — Appendix A sector distributions $\mathcal{D}_\alpha$ ($\alpha \in [0, \pi]$), probability measure and support proofs, all five moment formulas (`complexMoment`, Proposition 11), $\alpha = \pi$ complex Gaussian specialization, and `rademacherComplex`.
- [ComplexRandomPerm.lean](Papers/arxiv_2601_18232/ComplexRandomPerm.lean) — Row-monomial expansions of $Z^2$ and $Z_{\mathrm{B},2}^2$ and permutation-quadruple cycle-index collapse identities for $\psi_n(\mu_{2,2}, \mu_{1,1}^2, m, |\mu_{2,0}|^2)$ ($m \in \{1, 2\}$).
- [ComplexRandom.lean](Papers/arxiv_2601_18232/ComplexRandom.lean) — Assumption 7 (`ass:iid:matrices`, `IsIIDComplexMatrix`), Theorem 8 (`thm:double:cover:complex`), Corollary 9 (`cor:double:cover:complex`), Appendix J (`appx:double:cover:complex:equal`), and unconditional non-vacuity witnesses (`sectorDistribution Real.pi` and `rademacherComplex`).
- [BetheAndSPA.lean](Papers/arxiv_2601_18232/BetheAndSPA.lean) — Appendix B belief polytope $\mathcal{B}$, projection-matrix Lemma 14 ($\mathbf{V}_i$), Bethe free energy $F_{\mathrm{B}}$ and $Z_{\mathrm{B}}$, Appendix C SPA update rules, determinant ratio Lemma 17, and fixed-point consistency and PSD preservation Proposition 18 (plus non-vacuity witness).
- [StationarityEquiv.lean](Papers/arxiv_2601_18232/StationarityEquiv.lean) — Directional Wirtinger derivative of $F_{\mathrm{B}}$ and equivalence `isBetheStationaryPoint_iff_isLagrangianStationary` on `Complex.slitPlane`.
- [StationarityFixedPoint.lean](Papers/arxiv_2601_18232/StationarityFixedPoint.lean) — Appendix C Theorem 19 (`thm:stationary:fixedpoint`): forward direction (`betheStationaryPoint_to_spaFixedPoint`), sharp repaired reverse direction (`spaFixedPoint_to_betheStationaryPoint`, `spaFixedPoint_to_betheStationaryPoint_of_arg_bounds`), and positive-real biconditional (`interiorStationaryPoint_iff_spaFixedPoint_pos`).
- [StationarityCounterexample.lean](Papers/arxiv_2601_18232/StationarityCounterexample.lean) — $2 \times 2$ phase-winding counterexample (`exists_nondiag_posDef_spaFixedPoint_not_stationary_two`) to the unconstrained reverse direction of Theorem 19 and non-real complex non-vacuity witness (`exists_interior_stationary_and_logCompatible_spaFixedPoint_two`).

## Claim Coverage (`main_long.tex`)

| Paper Item | Location | Lean Declaration(s) |
|---|---|---|
| Sec. 2: $Z(\mathsf{N}(\boldsymbol{\theta})) = \mathrm{perm}(\boldsymbol{\theta})$ | `main_long.tex:323` | `nfgPartitionSum_eq_permanent` |
| Sec. 2: $Z(\mathsf{N}_{\mathrm{DE}}(\boldsymbol{\theta})) = \|\mathrm{perm}(\boldsymbol{\theta})\|^2$ | `main_long.tex:381-383` | `denfgPartitionSum₀_eq_normSq_permanent`, `denfgPartitionSumReal_eq_normSq_permanent` |
| Sec. 2: $Z(\mathsf{N}_{\mathrm{DE}}(\mathbf{0}_n, \boldsymbol{\epsilon})) = \mathrm{perm}(\boldsymbol{\epsilon})$ | `main_long.tex:384-385` | `denfgPartitionSum_zero_eq_permanent` |
| Sec. 5 / App. D Def. 20: Graph cover & $M$-cover | `main_long.tex:1311-1325` | `IsGraphCover`, `IsGraphMCover`, `doubleCoverKnnProj_isGraphMCover` |
| Sec. 5 Prop. 1 (`prop:double:cover:decomp`) | `main_long.tex:628-640`, `1350-1421` | `denfgDoubleCoverPartitionSum_eq_normSq`, `denfgBethe2PartitionSum_eq_sqrt_avg` |
| App. E: $\boldsymbol{\Phi}$-transform & $\mathcal{C}(\widehat{\mathcal{N}}_2)$ | `main_long.tex:1444-1537` | `phiMat_mul_edgeMatP_mul_phiMat`, `phiMat_mul_edgeMatC_mul_phiMat`, `hatNfgPartitionSum_eq_nfgDoubleCoverPartitionSum`, `IsValidHatConfig.colorGraph_degree_eq_two` |
| Sec. 5 Ex. ($n = 5$) | `main_long.tex:685-690`, `718-721` | `exampleFiveConfig_isValid`, `exampleFiveConfig_matchingPermPairs_card`, `exampleFiveConfig_matchingPermPairs_nontrivialCycleCount` |
| Sec. 5 Defs.: $Z_n$, $\psi_n$, $\Psi_n$ | `main_long.tex:733-757` | `cycleIndex`, `psiFun`, `PsiFun` |
| Sec. 5.1 Thm. 5 (`thm:double:cover:allone`) & App. F Lem. 21 | `main_long.tex:774-784`, `1555-1641` | `hatConfigPairAvg_eq_zero_of_one_zero_diff`, `thm_double_cover_allone_Z`, `thm_double_cover_allone_ZB2` |
| Sec. 5.1 Cor. 6 (`cor:double:cover:allone`) & App. G Lems. 22–23 | `main_long.tex:795-804`, `1671-1754` | `PsiFun_div_sq_factorial_relError_isBigO`, `PsiFun_div_sq_factorial_asymp`, `bSeq_relError_isBigO`, `cSeq_relError_isBigO`, `allOneZB2SumSq_div_isBigO`, `cor_double_cover_allone` |
| Sec. 5.2 Assump. 7 (`ass:iid:matrices`) | `main_long.tex:820-828` | `IsIIDComplexMatrix`, `exists_iidComplexMatrix_witness` |
| Sec. 5.2 Thm. 8 (`thm:double:cover:complex`) & App. H | `main_long.tex:832-841`, `1758-2021` | `thm_double_cover_complex_Z`, `thm_double_cover_complex_ZB2` |
| Sec. 5.2 Cor. 9 (`cor:double:cover:complex`), App. I Lem. 24, & $\mathcal{CN}(0,1)$ case | `main_long.tex:852-880`, `2024-2085` | `psiFun_one_asymptotic_pos`, `psiFun_two_asymptotic_pos`, `psiFun_one_asymptotic_zero`, `psiFun_two_asymptotic_zero`, `cor_double_cover_complex`, `cor_double_cover_complex_stdGaussian` |
| App. J (`appx:double:cover:complex:equal`) | `main_long.tex:2087-2110` | `appxJ_double_cover_complex_equal_Z`, `appxJ_double_cover_complex_equal_ZB2`, `appxJ_double_cover_complex_equal_asymp`, `exists_iidConstArgComplexMatrix_witness` |
| App. A Def. & Prop. 11: $\mathcal{D}_\alpha$ & moments | `main_long.tex:912-961` | `sectorDistribution`, `sectorDistribution_isProbabilityMeasure`, `sectorDistribution_moment_1_0`..`2_2` |
| App. B Defs. & Lem. 14: $\mathcal{B}$, $\mathbf{V}_i$, $F_{\mathrm{B}}$, $Z_{\mathrm{B}}$ | `main_long.tex:966-1085` | `beliefPolytope`, `edgeConsistency_iff_projMat`, `betheFreeEnergy`, `bethePartitionSum` |
| App. C Lem. 17 & Prop. 18: SPA det rule, consistency & PSD | `main_long.tex:1146-1202` | `spaLeftCheckUpdate_det_ratio`, `hadamardMul_rankOne_det_normSq`, `spaFixedPointBelief_edgeConsistency`, `spaFixedPointBelief_mem_beliefPolytope`, `exists_psd_spaFixedPoint_two` |
| App. C Thm. 19 (`thm:stationary:fixedpoint`) | `main_long.tex:1207-1272` | `betheStationaryPoint_to_spaFixedPoint`, `exists_nondiag_posDef_spaFixedPoint_not_stationary_two`, `spaFixedPoint_to_betheStationaryPoint`, `interiorStationaryPoint_iff_spaFixedPoint_pos`, `exists_interior_stationary_and_logCompatible_spaFixedPoint_two` |

## Formalization Notes

1. **Appendix I Lemma 24 (`main_long.tex:2037-2043`, `arXiv:2601.18232v1`):**
   - *Sign typo in the $m = 2$ linear term:* The stated formula writes $-\frac{c}{c - b}$ (which equals $+\frac{c}{b - c}$ for $b > c$), whereas the Taylor expansion around $x = 1/b$ gives $-\frac{c}{b - c}$, matching the paper's own formula for $C$ (`main_long.tex:2028-2029`). `AsymptoticsComplex.appxI_lemma_sign_counterexample` refutes the $-\frac{c}{c - b}$ term at $(a, b, c) = (0, 2, 1)$ under standard Lean axioms, and `psiFun_two_asymptotic_pos` proves the sharp expansion with `corComplexConst a b c = -(a - 2 * b - c) / b - c / (b - c)`.
   - *Boundary $c = 0$ remainder:* The stated bound $\mathcal{O}(c^n)$ vanishes for $n \ge 1$ when $c = 0$, whereas the remainder at $c = 0$ is super-exponentially decaying $\mathcal{O}((|a - mb| + 1)^n / n!)$ (hence $o(r^n)$ for every $r > 0$) and nonzero in general. `AsymptoticsComplex.appxI_lemma_zero_c_counterexample` refutes the $c = 0$ $\mathcal{O}(0^n)$ claim at $(a, b, c) = (0, 1, 0)$, while `psiFun_one_asymptotic_zero` and `psiFun_two_asymptotic_zero` prove the sharp $c = 0$ bounds, and `psiFun_one_div_bn_tendsto`, `psiFun_two_div_bn_sub_tendsto`, and `ComplexRandom.cor_double_cover_complex` establish Corollary 9 across all $0 \le c < b$.
2. **Appendix C Theorem 19 (`thm:stationary:fixedpoint`, `main_long.tex:1207-1211`, `arXiv:2601.18232v1`):**
   - Under the paper's principal-branch complex logarithm (`Complex.log` on `Complex.slitPlane`, `main_long.tex:1048`), the forward implication from interior stationary points of $F_{\mathrm{B}}$ to non-diagonal Hermitian SPA fixed points holds (`StationarityFixedPoint.betheStationaryPoint_to_spaFixedPoint`).
   - However, the unconstrained reverse direction fails in general because $\mathrm{Log}(z_1 \cdots z_k)$ can differ from $\sum_r \mathrm{Log}(z_r)$ by an integer multiple of $2\pi i$ around a cycle: `StationarityCounterexample.exists_nondiag_posDef_spaFixedPoint_not_stationary_two` exhibits a $2 \times 2$ matrix $\boldsymbol{\theta} = \begin{bmatrix} i & -i \\ -i & i \end{bmatrix}$ in `Complex.slitPlane` and a strictly positive-definite, non-diagonal, slit-plane SPA fixed point whose normalized beliefs are interior and real-positive yet fail `IsBetheStationaryPoint`.
   - Adding principal-branch logarithm compatibility (`SPAMessagesLogCompatible`, or the explicit argument-sum criterion in `spaFixedPoint_to_betheStationaryPoint_of_arg_bounds`) yields the sharp repaired reverse theorem (`spaFixedPoint_to_betheStationaryPoint`), holds unconditionally for positive real matrices and beliefs (`interiorStationaryPoint_iff_spaFixedPoint_pos`), and is non-vacuously realized on a non-real complex matrix (`exists_interior_stationary_and_logCompatible_spaFixedPoint_two`).
3. **Empirical figures:** Figures 3, 4, and 7 (`DENFG_SPA_alpha.png`, `DENFG_ZB2_alpha.png`, `DENFG_SPA_alpha_errorbar_4.png`, `DENFG_SPA_alpha_errorbar_10.png`) in `main_long.tex` report numerical Monte Carlo experiments and are outside formal proof scope.
