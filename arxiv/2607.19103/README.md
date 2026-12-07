# Integral Representations and Asymptotic Behaviors of the Multivariate Mittag-Leffler Function

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Damir Shamuratov, *"Integral representations and asymptotic behaviors of the Multivariate Mittag-Leffler function"*, `arXiv:2607.19103` (2026), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record three boundary hypotheses and one minor summation-limit adjustment identified while formalizing Damir Shamuratov, *"Integral representations and asymptotic behaviors of the Multivariate Mittag-Leffler function"*, `arXiv:2607.19103` (2026). The first three items cite the compiled paper, provide a compiling Lean counterexample in [`Errata.lean`](Papers/arxiv_2607_19103/Errata.lean) on the paper's canonical definitions, and identify the amended statement proved in the main formalization modules.

---

### 1. Coincident Transformed Poles in Residue Representations

- **Source location**: `arXiv:2607.19103`, Lemma 2.2, Lemma 2.3(i), Lemma 3.2 (eqs. `(3.10)`, `(3.13)`, `(3.17)`, `(3.21)`), Theorem 4.1(ii), Lemma 5.2 (and eq. `(5.10)`), and Theorem 5.3(ii).
- **Issue**: When two or more arguments belong to the interior Hankel regions $\Omega^{(+)}(\varepsilon_l; \eta_l)$, the residue representation evaluates simple-pole residues at $s = z_l^{1/\beta_l}$ with denominators $\prod_{i \ne l} (z_l^{\alpha_i/\alpha_l} - z_i)$. The source statements omit the pairwise non-coincidence hypothesis $z_l^{\alpha_i/\alpha_l} \ne z_i$ for $i \ne l$. When $z_l^{\alpha_i/\alpha_l} = z_i$, the integrand has a higher-order pole rather than simple poles, so the simple-pole residue denominators $\prod_{i \ne l} (z_l^{\alpha_i/\alpha_l} - z_i)$ vanish and the simple-pole residue sum fails to represent $E_{\alpha_1,\dots,\alpha_n}(z_1,\dots,z_n;\mu)$.
- **Counterexample (`Errata.lean`, `erratum_coincident_poles_counterexample`)**: Take $n = 3$, $\alpha = \beta = \gamma = 1$, $\mu = 1$, $\varepsilon = 1/2$, $\tau = 3\pi/4$, and $x = y = z = R$ for any real $R \ge 1$. All three arguments lie in $\Omega^{(+)}(\varepsilon; \tau)$, all three simple-pole denominators $R^1 - R$ vanish, whereas $E_{1,1,1}(R, R, R; 1) \ge 1 + R \to +\infty$.
- **Formalized statement**: Add the pairwise distinctness hypothesis $z_l^{\alpha_i/\alpha_l} \ne z_i$ for every $l$ in the interior-sector index set and every $i \ne l$ (proved in `ThreeVarIntegral.lean`, `MultivariateResidues.lean`, and `MainTheorems.lean`).

---

### 2. Upper Bound on $\eta$ and $\tau$ When $\max_{1 \le j \le n} \alpha_j > 1$

- **Source location**: `arXiv:2607.19103`, Lemma 2.2, Lemma 2.3(i), Lemma 3.2 (eqs. `(3.10)`, `(3.13)`, `(3.17)`), Theorem 4.1(ii), Lemma 5.2, and Theorem 5.3(ii).
- **Issue**: In Lemma 5.2 (and Lemma 3.2 for $n = 3$), the source assumes $\frac{\pi}{2}\prod_{j=1}^n \alpha_j < \eta \le \min\!\left(\pi,\, \pi\prod_{j=1}^n \alpha_j\right)$ and introduces the rescaled regions $\Omega^{(+)}(\varepsilon_j; \eta_j)$ with $\eta_j = \eta / \beta_j$ and $\beta_j = \prod_{i \ne j} \alpha_i$. Because $\Omega^{(+)}(\varepsilon_j; \eta_j)$ is defined via the principal argument $\arg(z_j) \in (-\pi, \pi]$, the sector condition $|\arg(z_j)| < \eta_j$ requires $\eta_j \le \pi$ (i.e. $\eta \le \pi \beta_j$) for the shifted contour rays $\arg(s) = \pm \eta_j$ to remain inside the principal logarithmic sheet without crossing the branch cut $(-\infty, 0]$. Whenever $\max_j \alpha_j > 1$, one can have $\beta_j < \min(1, \prod_{i=1}^n \alpha_i)$, allowing $\eta \le \min(\pi, \pi\prod_i \alpha_i)$ with $\eta_j > \pi$.
- **Counterexample (`Errata.lean`, `erratum_branch_cut_crossing_counterexample`)**: Take $n = 3$ with $(\alpha, \beta, \gamma) = (1/2, 1/2, 3/2)$, $\varepsilon = 1$, and $\eta = 3\pi/8$. Then $\alpha\beta\gamma = 3/8 < 2$, $\frac{\pi}{2}\alpha\beta\gamma = 3\pi/16 < \eta \le \min(\pi, \pi\alpha\beta\gamma) = 3\pi/8$, yet $\beta_3 = \alpha\beta = 1/4$, so $\eta_\gamma = \eta / (\alpha\beta) = 3\pi/2 > \pi$. Consequently the negative real point $z = -2$ satisfies $z \in \Omega^{(+)}(\varepsilon_\gamma; \eta_\gamma)$, crossing the principal branch cut $(-\infty, 0]$.
- **Formalized statement**: Require $\eta \le \pi \min_{1 \le j \le n} \beta_j$ in Lemma 2.2, Lemma 3.2 (including eqs. `(3.13)` and `(3.17)`), and Lemma 5.2, and $\tau < \pi \min_{1 \le j \le n} \beta_j$ in Lemma 2.3(i), Theorem 4.1(ii), and Theorem 5.3(ii).

---

### 3. Asymptotic Remainder Order Shift

- **Source location**: `arXiv:2607.19103`, Lemma 2.3, Theorem 4.1 (outer- and inner-sector asymptotic formulas; cf. the remainder estimate in eq. `(4.5)` of the proof), and Theorem 5.3 (outer- and inner-sector asymptotic formulas).
- **Issue**: Truncating the geometric expansion of $\prod_{j=1}^n (s^{1/\beta_j} - z_j)^{-1}$ at powers $m_j \in \{0, \dots, r_j - 1\}$ (with $r_j \ge 1$) leaves a remainder controlled by $\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}$. The source writes the remainder as $o\!\left(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}\right)$, which shifts the exponent by one power of $|z_j|^{-1}$ relative to the first omitted term.
- **Counterexample (`Errata.lean`, `erratum_asymptotic_littleO_shift_counterexample`)**: Take $n = 1$, $\alpha_1 = 1$, $\mu = 1/2$, $r_1 = 1$, and $z_1(t) = -t$ for $t \ge 1$. For $r_1 = 1$, the outer-sector principal sum has the single term $-(-t)^{-1}/\Gamma(-1/2) = -(2\sqrt{\pi})^{-1} t^{-1}$, while the $r_1 = 1$ truncation remainder $R_1(t) := E_{1}(-t; 1/2) - (-(-t)^{-1}/\Gamma(-1/2))$ has asymptotic expansion $R_1(t) = -\Gamma(-3/2)^{-1} t^{-2} + O(t^{-3})$ as $t \to +\infty$, where $-\Gamma(-3/2)^{-1} = -\frac{3}{4\sqrt{\pi}} \ne 0$. Hence $|R_1(t)| \cdot t^2 \to \frac{3}{4\sqrt{\pi}} \ne 0$, so $R_1(t) \ne o(|z_1|^{-1} \cdot |z_1|^{-1}) = o(t^{-2})$.
- **Formalized statement**: State the remainder in Lemma 2.3, Theorem 4.1, and Theorem 5.3 as $O\!\left(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}\right)$ (which immediately implies $o\!\left(\sum_{j=1}^n |z_j|^{-(r_j - 1)} \prod_{p=1}^n |z_p|^{-1}\right)$ when $\min_j |z_j| \to \infty$), as proved in `MainTheorems.lean`.

---

### 4. Swapped Summation Limits in Lemma 2.3

- **Source location**: `arXiv:2607.19103`, Lemma 2.3 (both inner- and outer-sector asymptotic formulas).
- **Issue**: In Lemma 2.3, the source prints the double sum as $\sum_{n=1}^{r_\beta} \sum_{m=1}^{r_\alpha} \frac{x^{-n} y^{-m}}{\Gamma(\mu - n\alpha - m\beta)}$ while pairing the remainder with $|x|^{-r_\alpha}$ and $|y|^{-r_\beta}$. Because $n$ indexes powers of $x^{-1}$ (associated with $\alpha$) and $m$ indexes powers of $y^{-1}$ (associated with $\beta$), the upper summation limits $r_\alpha$ and $r_\beta$ are transposed.
- **Formalized statement**: Use the aligned limits $n = 1, \dots, r_\alpha$ and $m = 1, \dots, r_\beta$ in `twoVarMittagLeffler_asymptotic_outer` and `twoVarMittagLeffler_asymptotic_inner` (`MainTheorems.lean`), matching the $n = 2$ specialization of Theorem 5.3.

## Source & Attribution

- **Title**: *Integral representations and asymptotic behaviors of the Multivariate Mittag-Leffler function*
- **Author(s)**: Damir Shamuratov
- **Copyright**: Copyright © 2026 Damir Shamuratov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.19103 (`arXiv:2607.19103v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope & Formalization Notes

All definitions, intermediate lemmas, contour integral representations, residue-crossing continuations, and large-argument asymptotic expansions in Sections 1–5 of `arXiv:2607.19103` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three boundary conditions required for mathematical soundness in the residue-crossing and asymptotic statements (together with a minor summation-limit correction in Lemma 2.3) are made explicit in the formal theorem hypotheses and documented with compiling counterexamples in `## Formalization Notes` and [`Errata.lean`](Papers/arxiv_2607_19103/Errata.lean):

1. **Pairwise distinct transformed poles**: In the residue formulas (Lemma 2.2, Lemma 3.2, equations `(3.13)` and `(3.17)`, Lemma 5.2) and inner-sector asymptotics (Lemma 2.3(i), Theorem 4.1(ii), Theorem 5.3(ii)), we assume $z_l^{\alpha_i/\alpha_l} \ne z_i$ for $i \ne l$ so that the simple-pole denominators $\prod_{i \ne l}(z_l^{\alpha_i/\alpha_l} - z_i)$ are nonzero.
2. **Branch-cut confinement when $\max_j \alpha_j > 1$**: In the multi-variable residue-crossing and inner-sector statements (Lemma 2.2, Lemma 2.3(i), Lemma 3.2, equations `(3.13)` and `(3.17)`, Lemma 5.2, Theorem 4.1(ii), Theorem 5.3(ii)), we assume $\eta \le \pi \min_{1 \le j \le n} \beta_j$ (and $\tau < \pi \min_{1 \le j \le n} \beta_j$ in Lemma 2.3(i) and Theorems 4.1(ii) and 5.3(ii)), ensuring that $\eta_j = \eta/\beta_j \le \pi$ so the rescaled Hankel contours $\Omega^{(+)}(\varepsilon_j; \eta_j)$ do not cross the principal branch cut $(-\infty, 0]$.
3. **Asymptotic remainder order**: In the large-argument asymptotic expansions (Lemma 2.3, Theorem 4.1, Theorem 5.3), the remainder bound is stated at its sharp rate $O\!\left(\sum_{j=1}^n |z_j|^{-r_j} \prod_{p=1}^n |z_p|^{-1}\right)$ (and hence $o\!\left(\sum_{j=1}^n |z_j|^{-(r_j - 1)} \prod_{p=1}^n |z_p|^{-1}\right)$).
4. **Aligned summation limits in Lemma 2.3**: In Lemma 2.3, the double sum runs over $n = 1, \dots, r_\alpha$ and $m = 1, \dots, r_\beta$, correcting the transposed limits in the source display.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, eq. `(1.4)` (Multivariate Mittag-Leffler series & specializations) | [`Defs.lean`](Papers/arxiv_2607_19103/Defs.lean) | `multivariateMittagLeffler`, `threeVarMittagLeffler`, `twoVarMittagLeffler`, `hankelLeftRegion`, `hankelRightRegion`, `betaScale`, `gammaShift`, `rescaledRadius`, `rescaledAngle` |
| Section 1–2 (Entirety, Hankel reciprocal-Gamma formula, sectorial denominator bounds) | [`HankelGamma.lean`](Papers/arxiv_2607_19103/HankelGamma.lean) | `hasSum_multivariateMittagLeffler`, `differentiable_multivariateMittagLeffler_coord`, `inv_Gamma_eq_hankelLogPolarIntegral_le_pi`, `outer_sector_denom_lb`, `inner_sector_denom_lb` |
| Section 5, Lemma 5.1, eqs. `(5.1)`–`(5.2)` ($n$-variable outer-sector Hankel integral) | [`MultivariateIntegral.lean`](Papers/arxiv_2607_19103/MultivariateIntegral.lean) | `multivariateHankelKernel`, `multivariateMittagLeffler_eq_hankelLogPolarIntegral`, `multivariateMittagLeffler_eq_hankelContourIntegral` |
| Section 5, Lemma 5.2, eqs. `(5.8)`–`(5.10)` ($n$-variable residue-crossing continuation) | [`MultivariateResidues.lean`](Papers/arxiv_2607_19103/MultivariateResidues.lean) | `multivariateResidueTerm`, `multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral`, `multivariateMittagLeffler_eq_residue_sum_add_hankelLogPolarIntegral_all` |
| Section 2–3, Lemmas 2.1, 2.2, 3.1, 3.2 & eqs. `(3.8)`, `(3.13)`, `(3.17)` (2- and 3-variable integral & residue representations) | [`ThreeVarIntegral.lean`](Papers/arxiv_2607_19103/ThreeVarIntegral.lean) | `twoVarMittagLeffler_eq_hankelContourIntegral`, `twoVarMittagLeffler_eq_residue_add_hankelLogPolarIntegral`, `threeVarMittagLeffler_eq_hankelContourIntegral`, `threeVarMittagLeffler_eq_singleVar_hankelContourIntegral`, `threeVarMittagLeffler_eq_one_residue_z`, `threeVarMittagLeffler_eq_two_residues_yz`, `threeVarMittagLeffler_eq_three_residues_add_hankelLogPolarIntegral` |
| Section 4–5, eqs. `(4.2)`, `(5.11)`–`(5.16)` (Geometric kernel expansion & remainder estimate) | [`Asymptotics.lean`](Papers/arxiv_2607_19103/Asymptotics.lean) | `prod_inv_sub_eq_sum_subsets`, `threeVar_inv_sub_eq_denom_decomp`, `asymptoticPrincipalSum`, `asymptoticRemainderGauge`, `exists_kernel_decomp_constant` |
| Section 2, 4, 5, Lemma 2.3, Theorem 4.1, Theorem 5.3 (Large-argument asymptotics & non-vacuity witnesses) | [`MainTheorems.lean`](Papers/arxiv_2607_19103/MainTheorems.lean) | `multivariateMittagLeffler_asymptotic_outer`, `multivariateMittagLeffler_asymptotic_inner`, `threeVarMittagLeffler_asymptotic_outer`, `threeVarMittagLeffler_asymptotic_inner`, `twoVarMittagLeffler_asymptotic_outer`, `twoVarMittagLeffler_asymptotic_inner`, `nonvacuity_lemma3_1_and_lemma5_1`, `nonvacuity_lemma3_2_and_lemma5_2` |
| Boundary-condition counterexamples | [`Errata.lean`](Papers/arxiv_2607_19103/Errata.lean) | `erratum_coincident_poles_counterexample`, `erratum_branch_cut_crossing_counterexample`, `erratum_asymptotic_littleO_shift_counterexample` |
| Root re-export | [`../arxiv_2607_19103.lean`](Papers/arxiv_2607_19103/) | Re-exports all modules in `Papers.arxiv_2607_19103` |
