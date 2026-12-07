# Formalization of arXiv:2606.22001v1 — *Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured Populations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Two minor statements in `evolutionary_entropy.tex` (`arXiv:2606.22001v1`) require slight boundary
or selection refinements. Neither affects any subsequent theorem in the paper; both are summarized
and documented in full below with formal counterexamples and sharp amended statements proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Small-exponent limit ($p \to 0^+$) at birth ($j = 1$)** (`evolutionary_entropy.tex:1475-1477, 1722-1739`): for $\alpha > 0$, $l_1(p) = 1 \not\to e^{-\alpha}$ (`Papers.arxiv_2606_22001.not_tendsto_expSurvivorship_one_exp_neg`); uniform convergence holds on $2 \le j \le \omega$ (`tendsto_uniform_expSurvivorship_nhdsWithin_zero`) and gives the uniform entropy limit on $2 \le A \le D \le \omega$ (`tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`).
2. **Nearest-integer phrasing in the rectangular regime** (`evolutionary_entropy.tex:2453-2457`): at $A = 469$, $D^\ast \in (682, 682.5)$ so $682$ is strictly nearer to $D^\ast$ than $683$, yet $F(469, 682) < F(469, 683)$ (`Papers.arxiv_2606_22001.rectMaximizer_469_not_nearest_optimizer`). The sharp discrete optimizer on $\{A, \dots, \omega\}$ lies in $\{\min(\lfloor D^\ast \rfloor, \omega), \min(\lceil D^\ast \rceil, \omega)\}$ (`exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`).

### 1. Small-exponent limit ($p \to 0^+$) at birth ($j = 1$)

- **Location**: `evolutionary_entropy.tex:1475-1477` (Section 3.2, after Proposition 3.1) and
  `evolutionary_entropy.tex:1722-1739` (Section 3.3), `arXiv:2606.22001v1`.
- **Source statement**: In the generalized exponential survivorship family
  $l_j = \exp(-\alpha ((j - 1) / (\omega - 1))^p)$ with $\alpha > 0$, the text states that as
  $p \to 0^+$, $l_j \to e^{-\alpha}$ uniformly (and hence for $\lambda = 1$ yields the uniform
  reproductive distribution on $[A, D]$).
- **Note**: Because $0^p = 0$ for every $p > 0$, the birth age class satisfies $l_1(p) = 1$
  identically for all $p > 0$, so $l_1(p) \to 1 \ne e^{-\alpha}$ whenever $\alpha > 0$.
- **Formal counterexample**:
  `Papers.arxiv_2606_22001.not_tendsto_expSurvivorship_one_exp_neg`
  (with `Papers.arxiv_2606_22001.tendsto_expSurvivorship_one_nhdsWithin_zero`) in
  `Papers/arxiv_2606_22001/ExponentialSurvivorship.lean`.
- **Formalization**: Uniform convergence $l_j(p) \to e^{-\alpha}$ as $p \to 0^+$ holds across all
  post-birth age classes $2 \le j \le \omega$
  (`Papers.arxiv_2606_22001.tendsto_uniform_expSurvivorship_nhdsWithin_zero`), which yields
  convergence of evolutionary entropy to the uniform formula $\log n / \mu$ for every reproductive
  interval $2 \le A \le D \le \omega$ when $\lambda = 1$
  (`Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`), and
  to the finite geometric entropy formula with effective ratio $q = 1/\lambda$ when $\lambda > 1$
  (`Papers.arxiv_2606_22001.tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero_of_one_lt_lam`).

### 2. Nearest-integer phrasing for the discrete rectangular-limit optimizer

- **Location**: `evolutionary_entropy.tex:2453-2457` (Section 4.2, immediately following
  Eq. (4.6)), `arXiv:2606.22001v1`.
- **Source statement**: After deriving the continuous maximizer
  $D^\ast = A - 1 + \exp(1 + W((2A - 1)/e))$, the text writes: *"In terms of the original discrete
  demographic problem, the admissible optimizer is the integer nearest to $D^*$ in
  $\{A,\ldots,\omega\}$."*
- **Note**: Although $F(x) = \log(x - A + 1) / ((A + x)/2)$ is strictly unimodal with unique
  continuous maximizer $D^\ast$, $F$ is asymmetric around $D^\ast$, so the nearest integer to
  $D^\ast$ need not maximize $F$ over integers. At $A = 469$, $D^\ast \in (682, 682.5)$, so $682$ is
  strictly nearer to $D^\ast$ than $683$, yet $F(469, 682) < F(469, 683)$ (equivalently
  $1152 \log 214 < 1151 \log 215$).
- **Formal counterexample**:
  `Papers.arxiv_2606_22001.rectMaximizer_469_not_nearest_optimizer` in
  `Papers/arxiv_2606_22001/RectangularRegime.lean`.
- **Formalization**: As already noted in Remark 4.5, strict unimodality restricts the discrete
  global maximizer over $D \ge A$ to the adjacent integers
  $\{\lfloor D^\ast \rfloor, \lceil D^\ast \rceil\}$
  (`Papers.arxiv_2606_22001.exists_mem_adjacent_isMaxOn_rectEntropyExt`), and over any finite
  admissible window $\{A, \dots, \omega\}$ ($1 \le A \le \omega$) to
  $\{\min(\lfloor D^\ast \rfloor, \omega), \min(\lceil D^\ast \rceil, \omega)\}$
  (`Papers.arxiv_2606_22001.exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`).

## Source & Attribution

- **Title**: *Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured Populations*
- **Authors**: Jorge Buescu, Saber N. Elaydi, Henrique M. Oliveira
- **Copyright**: Copyright © 2026 Jorge Buescu, Saber N. Elaydi, and Henrique M. Oliveira (retained under CC BY 4.0; no explicit copyright notice was supplied in the source `.tex` file)
- **Source**: [`https://arxiv.org/abs/2606.22001`](https://arxiv.org/abs/2606.22001) (`arXiv:2606.22001v1`, `q-bio.PE` and `math.DS`, submitted 2026-06-20, updated 2026-06-23; compiled source `evolutionary_entropy.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URL [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/) and legalcode [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source work is provided "as is" without warranties or representations of any kind (see Section 5 of CC BY 4.0, [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the modules under `Papers/arxiv_2606_22001/` and `Papers/arxiv_2606_22001.lean`), together with `README.md`, is an AI-generated formalization adapted from the source preprint by translating and formalizing its mathematical definitions, theorem statements, and proofs in Lean 4.
- **Non-Endorsement Notice**: No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Scope & Verification

- **Formalization basis**: Lean 4 (`v4.36.0`, `module` system) formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2606_22001`.
- **Library dependencies**: `Mathlib` and `PaperLib.Analysis.SpecialFunctions.LambertW` (principal branch `Real.lambertW` of the Lambert $W$ function).
- **Umbrella module**: `Papers/arxiv_2606_22001.lean` (`Papers.arxiv_2606_22001`).
- **Scope notes**:
  - Covers every mathematical definition, equation, proposition, lemma, theorem, corollary, and distributional similarity measure in Sections 2–5 of `arXiv:2606.22001v1`.
  - Section 5 and Appendix A also report empirical validation statistics across 130 animal demographic matrices extracted from the COMADRE database and phylogenetically corrected generalized least-squares (PGLS) regressions against the Open Tree of Life; those empirical dataset tabulations are statistical data analyses rather than mathematical theorems, while the mathematical similarity metrics ($O(p, q)$, $BC(p, q)$) and life-history summary quantities defined in Section 5 are formalized in `ScaleInvariance.lean`.

## Mathematical Overview

1. **Pure Leslie framework, replacement threshold, and constant-fertility evolutionary entropy (`LeslieFramework.lean`)**:
   - Formalizes pure Leslie matrices (`pureLeslieMatrix`), discrete population evolution $N_{k+1} = L N_k$ (`leslieStep`, `leslieTrajectory`), cumulative survivorship $l_j = \prod_{k=1}^{j-1} s_k$ (`cumSurvivorship`), the Euler–Lotka function $F(\lambda) = \sum_{j=1}^\omega l_j m_j / \lambda^j$ (`eulerLotkaFun`), Euler–Lotka survivorship weights $\ell_j = l_j / \lambda^j$ (`elWeight`, Definition 2.1), and the exact right-eigenvector and dominant-eigenvalue characterization (`exists_ne_zero_mulVec_pureLeslieMatrix_iff`, `abs_le_of_mulVec_pureLeslieMatrix_eq`).
   - Defines the demographic net reproductive number $R_0^{\mathrm{dem}} = \sum_{j=1}^\omega l_j m_j$ (`netReprodNumber`), proves strict anti-monotonicity and unique positive root existence of $F(\lambda) = 1$ on $(0, \infty)$ (`strictAntiOn_eulerLotkaFun`, `existsUnique_eulerLotka_pos`), and establishes the threshold equivalences $R_0^{\mathrm{dem}} > 1 \iff \lambda > 1$, $R_0^{\mathrm{dem}} = 1 \iff \lambda = 1$, and $R_0^{\mathrm{dem}} < 1 \iff \lambda < 1$ under $F(\lambda) = 1$.
   - Formalizes the reproductive distribution $p_j = \ell_j m_j$ (`reprodMass`, Definition 2.2), constant-fertility survivorship mass $S = \sum_{j=A}^D \ell_j = 1/f$ (`survMass`), first temporal moment $M = \sum_{j=A}^D j \ell_j$ (`firstMoment`), generation time $T = M/S$ (`genTime`, `intervalGenTime`), logarithmic survivorship dispersion $C = -\sum_{j=A}^D \ell_j \log \ell_j$ (`logDispersion`), Shannon entropy $\Psi = \log S + C/S$ (`shannonEntropy`, `intervalShannonEntropy`), and evolutionary entropy $H = \Psi / T = (S \log S + C)/M$ (`evolEntropy`, `intervalEvolEntropy`, `evolEntropy_intervalReprodDist`).

2. **Open-group Leslie models, scale invariance, and similarity metrics (`OpenGroupModel.lean`, `ScaleInvariance.lean`)**:
   - Formalizes open-group Leslie matrices (`openGroupLeslieMatrix`) with persistence probability $\rho \in [0, 1]$ and effective ratio $q = \rho / \lambda$ (`openGroupRatio`), proves the right-eigenvector characterization `exists_ne_zero_mulVec_openGroupLeslieMatrix_iff` of the open-group Euler–Lotka equation, and establishes geometric-tail survivorship weights $\ell_{\omega+k} = \ell_\omega q^k$ (`openGroupEl`), finite-time cohort extinction (`exists_openGroup_tail_lt_one`), the open-group Euler–Lotka series identity (`openGroup_eulerLotka_sum_eq`), and exact series evaluations for $S_\infty$, $M_\infty$, $C_\infty$, $T_\infty$, $\Psi_\infty$, and $H_\infty = \Psi_\infty / T_\infty$ (`openShannonEntropy_eq`, `openShannonEntropy_div_openGenTime_eq`).
   - Formalizes Definition 2.3, proves Theorem 2.4 (homogeneity / scale invariance of evolutionary entropy and generation time under $\widetilde{\ell}_j = c \ell_j$ for $c > 0$ in finite, open-group, and infinite-horizon models), and formalizes Remark 2.5 (degree-zero joint homogeneity in fertility and survivorship across finite, open-group, and 1-indexed infinite-series regimes).
   - Formalizes the overlap coefficient $O(p, q) = \sum_j \min(p_j, q_j)$ (`overlapCoeff`) and Bhattacharyya coefficient $BC(p, q) = \sum_j \sqrt{p_j q_j}$ (`bhattacharyyaCoeff`) from Section 5.3, proving $0 \le O(p, q) \le BC(p, q) \le 1$ and $O(p, p) = BC(p, p) = 1$, along with mean reproductive age (`meanReprodAge`).

3. **Generalized exponential survivorship and canonical distributions (`ExponentialSurvivorship.lean`)**:
   - Formalizes the two-parameter generalized exponential survivorship model $l_j = \exp(-\alpha ((j-1)/(\omega-1))^p)$ (`expSurvivorship`, Eq. (3.1)) and its canonical specializations: geometric Type II survivorship ($p = 1$, constant transition survivorship $s_j = \rho$, Eqs. (3.2)–(3.3)), Gaussian Type III survivorship ($p = 2$, exponentially decaying transitions and linearly increasing discrete hazard $h_j = \frac{\pi}{4e_0^2}(2j - 1)$), rectangular Type I survivorship ($p \to \infty$, uniform convergence $l_j \to 1$ on $1 \le j < \omega$ and stationary entropy limit `tendsto_intervalEvolEntropy_expSurvivorship_atTop`), and the singular small-exponent limit $p \to 0^+$ (uniform convergence $l_j \to e^{-\alpha}$ on $2 \le j \le \omega$, sharp stationary and geometric entropy limits `tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero` and `tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero_of_one_lt_lam`, and the birth-class counterexample `not_tendsto_expSurvivorship_one_exp_neg`), together with geometric-series divergence when $q \ge 1$.
   - Proves Proposition 3.1 (Eq. (3.4): uniform reproductive distribution $H = (\log n)/\mu$), Proposition 3.2 (Eq. (3.6): finite geometric reproductive distribution entropy formula $H_n$), and Proposition 3.3 (Eq. (3.9): infinite geometric reproductive distribution entropy formula $H_\infty = -\frac{(1-q)\log(1-q) + q\log q}{A(1-q)+q}$ for arbitrary positive scale $c > 0$, `infGeom_tsum_evolEntropy_eq`).

4. **Asymptotic entropy collapse and rectangular-limit maximization (`EntropyCollapse.lean`, `RectangularRegime.lean`)**:
   - Proves automatic summability of Shannon terms from finite mean (`summable_mul_log_of_summable_mean`), the maximum-entropy bound on $\mathbb{N}_0$ with fixed mean $\mu > 0$ (Eq. (4.3): $-\sum_{j=0}^\infty q_j \log q_j \le (\mu + 1)\log(\mu + 1) - \mu \log \mu$, with equality if and only if $q$ is geometric), Theorem 4.1 ($T_D \to \infty \iff M_D \to \infty$, and either implies $H(D) \to 0$), Corollary 4.3 (existence of a finite global entropy maximizer $D^\ast > A$), and Remark 4.4 (divergent vs. convergent first-moment dichotomy with automatic dispersion summability `summable_ell_mul_log_of_summable_firstMoment` and identification of the limit with $\Psi_\infty / T_\infty$, `tsum_evolEntropy_eq_shannon_div_genTime`).
   - Formalizes Section 4.2 and Remark 4.5: defines $F(x) = \frac{\log(x - A + 1)}{(A + x)/2}$ (`rectEntropyExt`, Eq. (4.4)), connects it to `intervalEvolEntropy`, computes its derivative, characterizes its critical equation $u \log u - u = 2A - 1$ (Eq. (4.5)), proves that the closed-form Lambert $W$ expression $D^\ast = A - 1 + e^{1 + W((2A - 1)/e)}$ (`rectMaximizer`, Eq. (4.6)) is the unique critical point and strict global maximizer on $[A, \infty)$, localizes the discrete global maximum to $\{\lfloor D^\ast \rfloor, \lceil D^\ast \rceil\}$ over $D \ge A$ (`exists_mem_adjacent_isMaxOn_rectEntropyExt`) and to $\{\min(\lfloor D^\ast \rfloor, \omega), \min(\lceil D^\ast \rceil, \omega)\}$ over $\{A, \dots, \omega\}$ (`exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`), and gives the counterexample at $A = 469$ refuting the source's nearest-integer phrasing (`rectMaximizer_469_not_nearest_optimizer`).

5. **Geometric reproductive regime and critical threshold theorem (`GeometricExtension.lean`, `CriticalThreshold.lean`)**:
   - Formalizes the truncated geometric reproductive distribution $q_k^{(n)} = q^k / Z(n)$ (`geomPartFun`, `truncGeomDist`, Eqs. (4.7)–(4.11)), proves Lemma 4.6 (Eq. (4.12): $m(n) = \frac{q}{1-q} - \frac{n q^n}{1 - q^n}$) and Lemma 4.7 ($\Psi(n) = \beta m(n) + \log Z(n)$ and $H(n) = \frac{\beta m(n) + \log Z(n)}{A + m(n)}$), constructs their continuous natural extensions $Z(x)$, $m(x)$, $T(x)$, $H(x)$, $F(x) = H(x) - \beta$, $\Phi(x)$, and $G(x) = \Phi(x) - F(x)$ on $(0, \infty)$, and links them directly to `intervalEvolEntropy` (`intervalEvolEntropy_eq_geomEntropyExt_of_geom`) and `infGeomEntropyFormula` (`geomEntropyLimit_eq_infGeomEntropyFormula`).
   - Proves Lemma 4.8 ($F'(x) = \frac{T'(x)}{T(x)}(\Phi(x) - F(x))$), Lemma 4.9 ($T'(x) > 0$ and $\Phi'(x) < 0$ for all $x > 0$), and Theorem 4.10 ($H(x)$ has at most one critical point on $[1, \infty)$, any critical point satisfies $x^\ast > 1$ and is a strict local and global maximum, `gt_one_of_deriv_geomEntropyExt_eq_zero`, `isLocalMax_of_deriv_geomEntropyExt_eq_zero`).
   - Proves Lemma 4.11 ($H'(1) > 0$), Lemma 4.12 ($H(x) \to H_\infty$ as $x \to \infty$), Lemma 4.13 ($F_\infty < 0 \iff q^A < 1 - q$ and $F_\infty > 0 \iff q^A > 1 - q$), and Theorem 4.14 (existence and uniqueness of the root $q_c(A) \in (0, 1)$ of $q^A + q - 1 = 0$, strict increase of $H(x)$ on $[1, \infty)$ for $q \le q_c(A)$, and unique interior strict global maximum of $H(x)$ on $(1, \infty)$ for $q > q_c(A)$), together with closed-form threshold evaluations $q_c(1) = 1/2$ and $q_c(2) = (\sqrt{5} - 1)/2$ and the discrete monotonicity and adjacent-integer maximization theorems for `intervalEvolEntropy`.

## Source-to-Module Mapping

| Paper Item (`evolutionary_entropy.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2.1: Pure Leslie matrix, survivorship $l_j$, Def. 2.1, & Eqs. (2.1)–(2.3) | `LeslieFramework.lean` | `pureLeslieMatrix`, `leslieStep`, `leslieTrajectory`, `cumSurvivorship`, `eulerLotkaFun`, `elWeight`, `eulerLotkaVec`, `exists_ne_zero_mulVec_pureLeslieMatrix_iff` |
| Sec. 2.2: $R_0^{\mathrm{dem}}$ & replacement threshold correspondence, Eqs. (2.4)–(2.5) | `LeslieFramework.lean` | `netReprodNumber`, `eulerLotkaFun_one`, `strictAntiOn_eulerLotkaFun`, `existsUnique_eulerLotka_pos`, `one_lt_netReprodNumber_iff_one_lt_lam`, `netReprodNumber_eq_one_iff_lam_eq_one`, `netReprodNumber_lt_one_iff_lam_lt_one` |
| Sec. 2.2: Def. 2.2, Eq. (2.6), & constant-fertility entropy functionals, Eqs. (2.7)–(2.15) | `LeslieFramework.lean` | `reprodMass`, `survMass`, `survMass_eq_inv_of_const_fertility`, `intervalReprodDist`, `firstMoment`, `genTime`, `intervalGenTime`, `logDispersion`, `shannonEntropy`, `intervalShannonEntropy`, `evolEntropy`, `intervalEvolEntropy`, `evolEntropy_intervalReprodDist` |
| Sec. 2.3: Open-group Leslie matrices, infinite geometric tail, & Eqs. (2.16)–(2.17) | `OpenGroupModel.lean` | `openGroupLeslieMatrix`, `openGroupRatio`, `openGroupEulerLotkaVec`, `exists_ne_zero_mulVec_openGroupLeslieMatrix_iff`, `openGroupEl`, `exists_openGroup_tail_lt_one`, `openGroup_eulerLotka_sum_eq`, `openSurvMass`, `openFirstMoment`, `openLogDispersion`, `openGenTime`, `openShannonEntropy`, `openShannonEntropy_eq`, `openShannonEntropy_div_openGenTime_eq`, `openEvolEntropy` |
| Sec. 2.4 & Sec. 5.3: Def. 2.3, Thm. 2.4, Remark 2.5, & overlap / Bhattacharyya similarity coefficients | `ScaleInvariance.lean` | `normalizedReprodMass_smul_left`, `normalizedGenTime_smul_left`, `normalizedEvolEntropy_smul_left`, `intervalGenTime_smul`, `intervalEvolEntropy_smul`, `openGenTime_smul`, `openEvolEntropy_smul`, `normalizedEvolEntropy_smul_both`, `tsumNormalizedGenTime_smul_left`, `tsumNormalizedEvolEntropy_smul_left`, `tsumNormalizedEvolEntropy_smul_both`, `overlapCoeff`, `bhattacharyyaCoeff`, `overlapCoeff_le_bhattacharyyaCoeff`, `bhattacharyyaCoeff_le_one`, `meanReprodAge` |
| Sec. 3.1–3.3: Generalized exponential model (Eqs. (3.1)–(3.3)); Prop. 3.1 (Eq. (3.4)); Prop. 3.2 (Eqs. (3.5)–(3.8)); Prop. 3.3 (Eq. (3.9)) | `ExponentialSurvivorship.lean` | `expSurvivorship`, `geomTransitionConst`, `expSurvivorship_succ_div_p_one`, `gaussianAlpha`, `discreteHazard_gaussian`, `tendsto_uniform_expSurvivorship_atTop`, `tendsto_intervalEvolEntropy_expSurvivorship_atTop`, `not_tendsto_expSurvivorship_one_exp_neg`, `tendsto_uniform_expSurvivorship_nhdsWithin_zero`, `tendsto_intervalEvolEntropy_expSurvivorship_nhdsWithin_zero`, `intervalEvolEntropy_of_const`, `finiteGeomEntropyFormula`, `intervalEvolEntropy_of_geom`, `infGeomEntropyFormula`, `infGeomShannon_div_infGeomGenTime`, `openEvolEntropy_self_eq_infGeomEntropyFormula`, `infGeom_tsum_evolEntropy_eq` |
| Sec. 4.1: Eqs. (4.1)–(4.2), max-entropy bound (Eq. (4.3)), Thm. 4.1, Remark 4.2, Cor. 4.3, & Remark 4.4 | `EntropyCollapse.lean` | `maxMeanEntropyBound`, `summable_mul_log_of_summable_mean`, `sum_shannon_le_maxMeanEntropyBound`, `tsum_shannon_le_maxMeanEntropyBound`, `tsum_shannon_eq_maxMeanEntropyBound_iff`, `tendsto_intervalGenTime_atTop_iff_firstMoment`, `tendsto_intervalEvolEntropy_zero_of_genTime_atTop`, `tendsto_intervalEvolEntropy_zero_of_firstMoment_atTop`, `exists_gt_isMaxOn_intervalEvolEntropy`, `tendsto_firstMoment_atTop_iff_not_summable`, `summable_ell_mul_log_of_summable_firstMoment`, `tendsto_intervalEvolEntropy_atTop_of_summable`, `tsum_evolEntropy_eq_shannon_div_genTime` |
| Sec. 4.2: Remark 4.5 & rectangular-limit optimization (Eqs. (4.4)–(4.6)) | `RectangularRegime.lean` | `rectEntropyExt`, `intervalEvolEntropy_eq_rectEntropyExt_of_const`, `hasDerivAt_rectEntropyExt`, `deriv_rectEntropyExt_eq_zero_iff`, `rectMaximizer`, `lt_rectMaximizer`, `deriv_rectEntropyExt_eq_zero_iff_eq_rectMaximizer`, `rectEntropyExt_lt_rectMaximizer`, `exists_mem_adjacent_isMaxOn_rectEntropyExt`, `exists_mem_adjacent_clamped_isMaxOn_rectEntropyExt`, `rectMaximizer_469_not_nearest_optimizer` |
| Sec. 4.3: Truncated geometric distribution (Eqs. (4.7)–(4.11)), natural extensions, Lemma 4.6 (Eq. (4.12)), & Lemmas 4.7–4.9 | `GeometricExtension.lean` | `geomPartFun`, `truncGeomDist`, `truncGeomMean_eq`, `truncGeomShannon_eq`, `truncGeomEntropy_eq`, `truncGeomEntropy_eq_finiteGeomEntropyFormula`, `geomZExt`, `geomMeanExt`, `geomGenTimeExt`, `geomEntropyExt`, `geomAuxF`, `geomAuxPhi`, `geomAuxG`, `intervalEvolEntropy_eq_geomEntropyExt_of_geom`, `hasDerivAt_geomAuxF`, `deriv_geomGenTimeExt_pos`, `deriv_geomAuxPhi_neg` |
| Sec. 4.3: Thm. 4.10, Lemmas 4.11–4.13, & Thm. 4.14 | `CriticalThreshold.lean` | `geomEntropyExt_critical_unique`, `geomEntropyExt_lt_of_deriv_eq_zero`, `isStrictLocalMax_of_deriv_geomEntropyExt_eq_zero`, `gt_one_of_deriv_geomEntropyExt_eq_zero`, `isLocalMax_of_deriv_geomEntropyExt_eq_zero`, `deriv_geomEntropyExt_one_pos`, `geomEntropyLimit_eq_infGeomEntropyFormula`, `tendsto_geomEntropyExt_atTop`, `geomAuxFLimit_lt_zero_iff`, `geomAuxFLimit_gt_zero_iff`, `existsUnique_critThreshold`, `critThreshold`, `critThreshold_one`, `critThreshold_two`, `strictMonoOn_geomEntropyExt_of_lt_critThreshold`, `existsUnique_critical_of_critThreshold_lt`, `strictMonoOn_intervalEvolEntropy_of_geom_le_critThreshold`, `exists_mem_adjacent_isMaxOn_intervalEvolEntropy_of_geom` |

## Module Layout

| Module | Role |
|:--- |:--- |
| `Papers/arxiv_2606_22001/LeslieFramework.lean` | Pure Leslie matrices, Euler–Lotka eigenvector characterization, $R_0^{\mathrm{dem}}$ threshold correspondence, and constant-fertility evolutionary entropy functionals |
| `Papers/arxiv_2606_22001/OpenGroupModel.lean` | Open-group Leslie matrices, right-eigenvector Euler–Lotka equivalence, geometric-tail survivorship, and exact infinite-series entropy functionals |
| `Papers/arxiv_2606_22001/ScaleInvariance.lean` | Degree-zero homogeneity / scale invariance of generation time and evolutionary entropy, overlap and Bhattacharyya similarity coefficients, and mean reproductive age |
| `Papers/arxiv_2606_22001/ExponentialSurvivorship.lean` | Generalized exponential survivorship ($p = 1, 2, \to \infty, \to 0^+$) and canonical uniform, finite geometric, and infinite geometric reproductive distributions |
| `Papers/arxiv_2606_22001/EntropyCollapse.lean` | Maximum-entropy bound on $\mathbb{N}_0$, asymptotic entropy collapse, finite maximizer existence, and divergent/convergent first-moment dichotomy |
| `Papers/arxiv_2606_22001/RectangularRegime.lean` | Rectangular-limit continuous natural extension, closed-form Lambert $W$ global maximizer, discrete adjacent-integer candidate theorems, and nearest-integer counterexample |
| `Papers/arxiv_2606_22001/GeometricExtension.lean` | Truncated geometric reproductive distribution, continuous natural extensions, bridges to Sections 2–3, and differential identities |
| `Papers/arxiv_2606_22001/CriticalThreshold.lean` | Unimodality of the Type II critical point, initial growth, asymptotic sign criterion, critical threshold $q_c(A)$, and discrete consequences |
| `Papers/arxiv_2606_22001.lean` | Umbrella module re-exporting all submodules under `Papers/arxiv_2606_22001/` |
