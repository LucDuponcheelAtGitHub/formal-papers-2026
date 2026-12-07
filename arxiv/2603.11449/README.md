# Integral Mean Estimates for $(\alpha,\beta)$-Harmonic Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of all compiled mathematical results from Zhi-Gang Wang, Brindha Valson E, and R. Vijayakumar, *Integral mean estimates for $(\alpha,\beta)$-harmonic functions* (`arXiv:2603.11449v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms.

## Formalization Notes

All source citations below refer to the compiled LaTeX file `Integral_means_2026__3.12_.tex` of `arXiv:2603.11449v1` (dated 2026-03-12).

### 1. Conjugation Symmetry for Complex Parameters (Section 1, line 128)

- **Compiled source**: With $\alpha, \beta \in \mathbb{C}$ (line 114), line 128 states: *"If $w$ is $(\alpha,\beta)$-harmonic, then $\overline{w}$ is $(\beta,\alpha)$-harmonic."*
- **Note**: Complex conjugation of $\Delta_{\alpha,\beta} w = 0$ interchanges $\partial_z$ and $\partial_{\bar{z}}$ while also conjugating the scalar parameters $\alpha, \beta$, yielding $\Delta_{\overline{\beta},\overline{\alpha}} \overline{w} = 0$ rather than $\Delta_{\beta,\alpha} \overline{w} = 0$ when $\alpha$ or $\beta$ has nonzero imaginary part.
- **Counterexample**: `Papers.arxiv_2603_11449.not_isAlphaBetaHarmonic_conj_counterexample` (`Operators.lean`) takes $\alpha = 1$, $\beta = i$, and $w(z) = 1 + i |z|^2$. Then $w$ is $(1, i)$-harmonic on $\mathbb{D}$, whereas $\Delta_{i,1}(\overline{w})(0) = -2i \ne 0$, so $\overline{w}$ is not $(i, 1)$-harmonic.
- **Amended statements**: `IsAlphaBetaHarmonic.conj` proves that $w$ is $(\alpha,\beta)$-harmonic iff $\overline{w}$ is $(\overline{\beta},\overline{\alpha})$-harmonic for all $\alpha, \beta \in \mathbb{C}$; `IsAlphaBetaHarmonic.conj_ofReal` recovers the $(\beta,\alpha)$ symmetry for $\alpha, \beta \in \mathbb{R}$.

### 2. Omitted $|c_{\alpha,\beta}|$ Factor in Theorem 1 Uniform Bound (Section 3, lines 315 & 353)

- **Compiled source**: In Theorem 1, line 315 (and line 353 of the proof) states:
  $$M_p(r, w) \le \exp\left(\frac{\pi}{2}|\mathrm{Im}(\alpha - \beta)|\right) B(\alpha,\beta) \|f\|_{L^p(\mathbb{T})}, \quad B(\alpha,\beta) := \frac{\Gamma(\mathrm{Re}(\alpha+\beta)+1)}{\Gamma^2\left(\frac{\mathrm{Re}(\alpha+\beta)}{2}+1\right)}.$$
- **Note**: Line 334 of the proof bounds $|c_{\alpha,\beta}| F(-\mathrm{Re}(\alpha+\beta)/2, -\mathrm{Re}(\alpha+\beta)/2; 1; r^2)$ by $|c_{\alpha,\beta}| B(\alpha,\beta)$, and the factor $|c_{\alpha,\beta}|$ is inadvertently omitted when writing lines 315 and 353. Whenever $|c_{\alpha,\beta}| > 1$, the bound without $|c_{\alpha,\beta}|$ fails.
- **Counterexample**: `Papers.arxiv_2603_11449.theorem1_moreover_counterexample` (`IntegralMeans.lean`) takes $\alpha = 1/2$, $\beta = -1/2$ (satisfying $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and $\mathrm{Re}(\alpha+\beta) = 0 > -1$), $f \equiv 1 \in C(\mathbb{T}) \cap L^1(\mathbb{T})$, $p = 1$, and $r = 0$. Then $K_{\alpha,\beta}[f]$ solves the Dirichlet problem, $B(1/2, -1/2) = 1$, and $|c_{1/2, -1/2}| = \pi / 2$, giving
  $$\exp\left(\frac{\pi}{2}|\mathrm{Im}(\alpha-\beta)|\right) B(\alpha,\beta) \|f\|_{L^1(\mathbb{T})} = 1 < \frac{\pi}{2} = M_1\left(0, K_{1/2,-1/2}[1]\right).$$
- **Formalized statement**: `diskIntegralMean_poissonIntegralAB_le_uniform` establishes the uniform bound with the restored factor $|c_{\alpha,\beta}|$.

### 3. Sharpness Formula for $K_{\alpha,\beta}[1]$ in Theorem 1 Proof (Section 3, line 357)

- **Compiled source**: In the sharpness proof of Theorem 1 (line 357), under $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$, $\mathrm{Re}(\alpha+\beta) > -1$, $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$, and $f \equiv 1$, the proof states:
  $$w_0(z) = c_{\alpha,\beta} F\left(-\frac{\mathrm{Re}(\alpha+\beta)}{2}, -\frac{\mathrm{Re}(\alpha+\beta)}{2}; 1; r^2\right).$$
- **Note**: For $f \equiv 1$, the Poisson-type integral actually evaluates to $K_{\alpha,\beta}[1](z) = c_{\alpha,\beta} F(-\alpha, -\beta; 1; |z|^2)$ (`poissonIntegralAB_const_one`). When $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$ but $\alpha \ne \beta$, $F(-\alpha, -\beta; 1; |z|^2)$ does not in general agree with $F(-\mathrm{Re}(\alpha+\beta)/2, -\mathrm{Re}(\alpha+\beta)/2; 1; |z|^2)$ for $r > 0$.
- **Counterexample**: `Papers.arxiv_2603_11449.theorem1_sharpness_formula_counterexample` (`IntegralMeans.lean`) takes $\alpha = 1$, $\beta = 0$, and $z = 1/2$, satisfying all stated hypotheses ($\alpha, \beta \notin \mathbb{Z}^-$, $\mathrm{Re}(\alpha+\beta) = 1 > -1$, $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta) = 0$, $|z| < 1$), where $K_{1,0}[1](1/2) = 1$ while $c_{1,0} F(-1/2, -1/2; 1; 1/4) \ge 17/16 > 1$.
- **Amended statements**: `diskIntegralMean_poissonIntegralAB_sharp` proves exact sharpness of Eq. (3.1) for all $r \in [0, 1)$ when $\alpha = \beta \in (-1/2, \infty)$ with $f \equiv 1$, and `diskIntegralMean_poissonIntegralAB_sharp_zero` proves exact sharpness at $r = 0$ for all $\alpha, \beta \in \mathbb{C}$ with $\mathrm{Im}(\alpha) = \mathrm{Im}(\beta)$.

### 4. Candidate Extremal Family in Theorem 2 Sharpness Proof (Section 3, lines 450–456 & 470–473)

- **Compiled source**: In the sharpness proof of Theorem 2, lines 450–456 take $f_\rho(e^{is}) = (1 - \rho^2)^{2/(1-p)} (1 + \cos s)^{1/(p-1)} e^{is}$ for $0 < \rho < 1$ and state that $\lim_{r = \rho \to 1} (1 - r^2)^{1+1/p} |w_z| / \|f\|_{L^p(\mathbb{T})} = C_{0,0,p}$ (and similarly $g_\rho$ on lines 470–473 for $D_{0,0,p}$).
- **Note**: Because $(1 - \rho^2)^{2/(1-p)}$ is independent of $s$, it factors out of both $|w_z|$ and $\|f_\rho\|_{L^p(\mathbb{T})}$ and cancels from the ratio, leaving the fixed smooth boundary datum $(1 + \cos s)^{1/(p-1)} e^{is}$. Consequently, the normalized ratio tends to $0$ rather than $C_{0,0,p} > 0$ as $\rho \to 1^-$.
- **Counterexample**: `Papers.arxiv_2603_11449.theorem2_proof_extremal_counterexample` (`DerivativeEstimates.lean`) verifies at $p = 2$ that $f_\rho \in L^2(\mathbb{T})$ has strictly positive norm for every $\rho \in (0, 1)$, that the normalized ratio $(1 - \rho^2)^{3/2} |\partial_z K_{0,0}[f_\rho](\rho)| / \|f_\rho\|_{L^2(\mathbb{T})}$ converges to $0$ as $\rho \to 1^-$, and that $C_{0,0,2} = \sqrt{2} > 0$.
- **Amended proof**: Asymptotic sharpness of $C_{\alpha,\beta,p}$ and $D_{\alpha,\beta,p}$ as $\alpha, \beta \to 0$ holds and is proved in `tendsto_derivBoundConstZ_zero`, `tendsto_derivBoundConstBar_zero`, `norm_wirtingerDz_poissonIntegralAB_zero_zero_sharp`, and `norm_wirtingerDbar_poissonIntegralAB_zero_zero_sharp` using the smooth Hölder extremal families `derivExtremalZ` and `derivExtremalBar`.

### 5. Subharmonicity of General $(\alpha,\beta)$-Harmonic Functions (Section 4, Proposition 2, lines 641–667)

- **Compiled source**: Proposition 2 (lines 641–643) states: *"For $\alpha > 0$ and $\beta > 0$, $(\alpha,\beta)$-harmonic functions are subharmonic on $\mathbb{D}$."*
- **Note**: The proof (lines 644–667) analyzes only the canonical radial function $F(z) = {}_2F_1(-\alpha, -\beta; 1; |z|^2)$. For general $(\alpha,\beta)$-harmonic functions with $\alpha, \beta > 0$, the space is linear (closed under negation), so $-F$ is real-valued and $(\alpha,\beta)$-harmonic yet strictly superharmonic; moreover, even strictly positive real-valued $(\alpha,\beta)$-harmonic functions need not be subharmonic. In addition, the proof's application of Lemma 6 to the Taylor series $F(-\alpha, -\beta; 1; u) = \sum a_n u^n$ requires $a_n > 0$ for all $n$, which fails when $\alpha \ge 1$ or $\beta \ge 1$.
- **Counterexamples**:
  - `Papers.arxiv_2603_11449.prop2_counterexample` (`SeriesConvergence.lean`): for $\alpha = \beta = 1$, $w(z) = -(1 + |z|^2)$ is real-valued and $(1,1)$-harmonic on $\mathbb{D}$, yet fails `TauCeti.SubharmonicOn` on $\mathbb{D}$ (violating the circular mean-value inequality at $a = 0$, $r = 1/2$).
  - `Papers.arxiv_2603_11449.prop2_counterexample_positive` (`SeriesConvergence.lean`): for $\alpha = \beta = 1$, $w(z) = 1 + |z|^2 + \frac{7}{5}\mathrm{Re}(z^2(1 - |z|^2/3))$ is real-valued, strictly positive on $\mathbb{D}$, and $(1,1)$-harmonic, yet fails `TauCeti.SubharmonicOn` on $\mathbb{D}$ (violating the circular mean-value inequality at $a = 6/7$, $r = 1/14$).
- **Amended statements**: `subharmonicOn_canonical_radial` (and `isCircleSubharmonicOn_canonical_radial`, via `laplacian_canonicalRadial_eq` proved for all $\alpha, \beta > 0$ using Euler's transformation) establishes that the canonical radial function $z \mapsto {}_2F_1(-\alpha, -\beta; 1; |z|^2)$ is $(\alpha,\beta)$-harmonic and subharmonic (`TauCeti.SubharmonicOn` / `IsCircleSubharmonicOn`) on $\mathbb{D}$.

### 6. Missing Moduli on Pochhammer Factors in Theorem 4(i) (Section 4, line 675)

- **Compiled source**: Theorem 4(i) (line 675) states:
  $$|c_k| \le |c_{\alpha,\beta}| \frac{(\alpha+1)_k}{k!} \|f\|_{L^p(\mathbb{T})}, \quad |c_{-k}| \le |c_{\alpha,\beta}| \frac{(\beta+1)_k}{k!} \|f\|_{L^p(\mathbb{T})}.$$
- **Note**: Under $\alpha, \beta \in \mathbb{C} \setminus \mathbb{Z}^-$ and $\mathrm{Re}(\alpha+\beta) > -1$, the Pochhammer symbols $(\alpha+1)_k$ and $(\beta+1)_k$ can be negative (or non-real complex), so omitting the modulus makes the inequality fail (or ill-typed over $\mathbb{C}$).
- **Counterexample**: `Papers.arxiv_2603_11449.theorem4_part1_missing_abs_counterexample` (`CoefficientEstimates.lean`) takes $\alpha = -3/2$, $\beta = 2$ (satisfying $\alpha, \beta \notin \mathbb{Z}^-$ and $\alpha + \beta = 1/2 > -1$), $k = 1$, $p = \infty$, and $f(\zeta) = \zeta$, where $(\alpha+1)_1 = -1/2 < 0$ renders the un-absoluted right-hand side strictly negative while $|c_1| \ge 0$.
- **Amended statements**: `norm_coeff_pos_le` and `norm_coeff_neg_le` prove the estimates with $|(\alpha+1)_k|$ and $|(\beta+1)_k|$.

### 7. Swapped Parameters in Theorem 4(ii) (Section 4, line 676)

- **Compiled source**: Theorem 4(ii) (line 676) states:
  $$\frac{k!}{(\beta+1)_k} |c_k| + \frac{k!}{(\alpha+1)_k} |c_{-k}| \le 2 |c_{\alpha,\beta}| C_q \|f\|_{L^p(\mathbb{T})}.$$
- **Note**: Compared with the proof (line 730), the parameters $\alpha$ and $\beta$ are swapped in the denominators of line 676 (and written without moduli): $c_k$ is proportional to $(\alpha+1)_k / k!$ and $c_{-k}$ to $(\beta+1)_k / k!$.
- **Counterexample**: `Papers.arxiv_2603_11449.theorem4_part2_swapped_params_counterexample` (`CoefficientEstimates.lean`) takes $\alpha = 3$, $\beta = 0$ ($\alpha, \beta \ge 0$, $\alpha + \beta = 3 > -1$), $k = 1$, $p = \infty$, $q = 1$, and $f(\zeta) = \zeta$, where the swapped left-hand side equals $4 > 4/\pi = 2 |c_{3,0}| C_1 \|f\|_\infty$.
- **Formalized statement**: `weighted_coeff_sum_le` establishes
  $$\frac{k!}{|(\alpha+1)_k|} |c_k| + \frac{k!}{|(\beta+1)_k|} |c_{-k}| \le 2 |c_{\alpha,\beta}| C_q \|f\|_{L^p(\mathbb{T})}$$
  for Hölder conjugate exponents $p, q \in [1, \infty]$, $k \ge 1$, and nonvanishing $(\alpha+1)_k, (\beta+1)_k \ne 0$.

## Source & Attribution

- **Title**: *Integral mean estimates for $(\alpha,\beta)$-harmonic functions*
- **Author(s)**: Zhi-Gang Wang, Brindha Valson E, R. Vijayakumar
- **Copyright**: Copyright © 2026 Zhi-Gang Wang, Brindha Valson E, R. Vijayakumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11449 (`arXiv:2603.11449v1`, submitted 2026-03-12, `Integral_means_2026__3.12_.tex`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0) — applies to the Lean 4 formalization code in this repository, alongside the CC BY 4.0 attribution for the source preprint.
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All 16 core items (Lemmas 1–6, Theorems 1–5, Theorem A, Propositions 1–2, Corollaries 1–2) and both remarks from the compiled LaTeX source (`Integral_means_2026__3.12_.tex`, lines 1–988) are formalized inside `namespace Papers.arxiv_2603_11449`.
- **Canonical carriers**: Built directly on Mathlib's `ordinaryHypergeometric`, `ascPochhammer`, `Complex.Gamma`, `Real.Gamma`, `InnerProductSpace.HarmonicOnNhd`, `Laplacian.laplacian`, and `poissonKernel`; TauCeti's `TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`, `TauCeti.planarPoissonIntegral`, and `TauCeti.SubharmonicOn`; and PaperLib's hypergeometric summation/Gauss/connection/Kummer identities, `Complex.diskIntegralMeanLp`, `Complex.MemDiskHardySpace`, and Biernacki–Krzyż monotonicity machinery.
- **Exponent-range note on Theorem 2**: The statement of Theorem 2 in the source writes $1 \le p < \infty$ while its proof applies Hölder's inequality with conjugate exponent $1/p + 1/q = 1$ for $1 < p \le \infty$ (at $p = 1$, $q = \infty$ leaves the hypergeometric/Gamma formulas in terms of $q$ undefined). The formalization proves Theorem 2 for all $1 < p < \infty$ (`Real.HolderConjugate p q`) as well as the endpoint $p = \infty$ ($q = 1$), while the $p = 1$ first-derivative estimate is formalized in Theorem 5.
- **Source discrepancies**: Seven verified statement/proof discrepancies in `arXiv:2603.11449v1` are documented with compiling counterexamples and amended theorems in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source sections / items | Main declarations |
|:--- |:--- |:--- |
| `Preliminaries.lean` | §2.1 Jensen's inequality; §2.4 Eqs. (2.1)–(2.2); Lemmas 2, 4, 6 | `jensen_integral_weight`, `ordinaryHypergeometric_euler_transform_complex`, `tendsto_ordinaryHypergeometric_one_left`, `deriv_ordinaryHypergeometric`, `monotoneOn_ordinaryHypergeometric_Ioo`, `antitoneOn_ordinaryHypergeometric_Ioo`, `integral_one_add_sq_sub_two_mul_cos_rpow`, `strictMonoOn_Ioo_tsum_pow_div_of_monotone_nonconst`, `strictAntiOn_Ioo_tsum_pow_div_of_antitone_nonconst` |
| `Operators.lean` | §1 $\Delta_{\alpha,\beta}$, conjugation symmetry, Dirichlet problem; §2.2–2.3 $M_p(r,f)$, $H_G^p(\mathbb{D})$, $h_{\alpha,\beta}^p(\mathbb{D})$, $L^p(\mathbb{T})$, subharmonicity; §4 $\mathcal{D}$ | `wirtingerDz`, `wirtingerDbar`, `eulerDiffOp`, `deltaAlphaBeta`, `IsAlphaBetaHarmonic`, `IsAlphaBetaHarmonic.conj`, `not_isAlphaBetaHarmonic_conj_counterexample`, `isAlphaBetaHarmonic_zero_zero_iff_harmonicOnNhd`, `SolvesAlphaBetaDirichlet`, `circleLpNorm`, `MemCircleLp`, `diskIntegralMean`, `MemGenHardySpace`, `MemAlphaBetaHardySpace`, `IsCircleSubharmonicOn`, `subharmonicOn_iff_circleAverage`, `isCircleSubharmonicOn_iff_subharmonicOn`, `subharmonicOn_of_laplacian_nonneg`, `isCircleSubharmonicOn_of_laplacian_nonneg` |
| `KernelBounds.lean` | §1 $u_{\alpha,\beta}$; §2.4 $c_{\alpha,\beta}$, $K_{\alpha,\beta}$, Lemmas 3, 5; §3 Eq. (3.3) | `uKernel`, `poissonNormConst`, `poissonKernelAB`, `norm_uKernel_le`, `wirtingerDeriv_uKernel_apply_one`, `conjWirtingerDeriv_uKernel_apply_one`, `uKernel_deltaAlphaBeta_eq_zero`, `iterWirtingerDz`, `iterWirtingerDbar`, `uKernelDerivBoundConst`, `norm_iterWirtingerDz_iterWirtingerDbar_uKernel_le` |
| `SeriesODE.lean` | §4 Theorem A (necessity via angular Fourier ODE) | `angFourierCoeff`, `angFourierCoeff_ode`, `radialModePos`, `radialModeNeg`, `angFourierCoeff_eq_mul_radialModePos`, `angFourierCoeff_eq_mul_radialModeNeg`, `exists_angFourierCoeff_eq_radialMode` |
| `PoissonKernelCalculus.lean` | §2.4 Lemma 1 (sufficiency & calculus of $K_{\alpha,\beta}[f]$) | `poissonIntegralAB`, `contDiffOn_poissonIntegralAB`, `wirtingerDz_poissonIntegralAB`, `wirtingerDbar_poissonIntegralAB`, `iterWirtingerDz_iterWirtingerDbar_poissonIntegralAB`, `poissonIntegralAB_isAlphaBetaHarmonic`, `poissonIntegralAB_const_one`, `poissonIntegralAB_solvesAlphaBetaDirichlet` |
| `SeriesConvergence.lean` | §4 Theorem A (sufficiency & $C^\infty$ convergence); Prop. 1 on series; Prop. 2 (counterexamples & repaired radial theorem) | `HasUnitConvergenceRadius`, `abSeries`, `summable_sup_iteratedFDeriv_abSeries`, `contDiffOn_abSeries`, `abSeries_isAlphaBetaHarmonic`, `eulerDiffOp_abSeries`, `prop2_counterexample`, `prop2_counterexample_positive`, `laplacian_canonicalRadial_eq`, `subharmonicOn_canonical_radial`, `isCircleSubharmonicOn_canonical_radial` |
| `SeriesAndDirichlet.lean` | §2.4 Lemma 1 (full `↔` & classical `poissonKernel` bridge); §4 Theorem A (full `↔` & uniqueness), Prop. 1 | `isAlphaBetaHarmonic_iff_exists_abSeries`, `existsUnique_abSeries_of_isAlphaBetaHarmonic`, `eulerDiffOp_isAlphaBetaHarmonic`, `poissonIntegralABCoeff`, `abSeries_coeff_eq_poissonIntegralABCoeff`, `solvesAlphaBetaDirichlet_iff_poissonIntegralAB`, `poissonIntegralAB_zero_zero_eq_circleAverage_poissonKernel` |
| `IntegralMeans.lean` | §3 Theorem 1 (sharp bound, repaired uniform bound, sharpness, Hardy membership, formalization notes counterexamples), Corollary 1, Theorem 3, Remark 1 | `integralMeanBoundConst`, `diskIntegralMean_poissonIntegralAB_le`, `diskIntegralMean_poissonIntegralAB_le_uniform`, `diskIntegralMean_poissonIntegralAB_sharp`, `diskIntegralMean_poissonIntegralAB_sharp_zero`, `memAlphaBetaHardySpace_poissonIntegralAB`, `theorem1_moreover_counterexample`, `theorem1_sharpness_formula_counterexample`, `diskIntegralMean_realKernelAlphaHarmonic_le`, `diskIntegralMean_realKernelAlphaHarmonic_sharp`, `diskIntegralMean_iterWirtinger_poissonIntegralAB_le`, `diskIntegralMean_iterWirtinger_poissonIntegralAB_le_uniform` |
| `DerivativeEstimates.lean` | §3 Theorem 2 (bounds, asymptotic sharpness, candidate-extremal counterexample); §4 Theorem 5, Remark 2 | `derivBoundFnZ`, `derivBoundConstZ`, `derivBoundFnBar`, `derivBoundConstBar`, `norm_wirtingerDz_poissonIntegralAB_le`, `norm_wirtingerDz_poissonIntegralAB_le_const`, `norm_wirtingerDbar_poissonIntegralAB_le`, `norm_wirtingerDbar_poissonIntegralAB_le_const`, `tendsto_derivBoundConstZ_zero`, `tendsto_derivBoundConstBar_zero`, `norm_wirtingerDz_poissonIntegralAB_zero_zero_sharp`, `norm_wirtingerDbar_poissonIntegralAB_zero_zero_sharp`, `theorem2_proof_extremal_counterexample`, `weighted_wirtinger_poissonIntegralAB_le_one`, `weighted_wirtinger_poissonIntegralAB_le_of_one_lt`, `weighted_wirtinger_poissonIntegralAB_le_top`, `schwarz_pick_harmonic_of_poissonIntegral` |
| `CoefficientEstimates.lean` | §4 Theorem 4 (amended bounds & counterexamples), Corollary 2 (Shi–Li–Lian with sharpness) | `cosLpConst`, `cosLpConst_le_one`, `cosLpConst_one`, `norm_coeff_pos_le`, `norm_coeff_neg_le`, `weighted_coeff_sum_le`, `coeff_sum_zero_zero_top_le`, `theorem4_part1_missing_abs_counterexample`, `theorem4_part2_swapped_params_counterexample`, `harmonic_coeff_le`, `harmonic_coeff_pos_eq_of_monomial`, `harmonic_coeff_neg_eq_of_conj_monomial`, `harmonic_coeff_sum_le`, `harmonic_coeff_sum_top_le` |
