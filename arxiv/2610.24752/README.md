# Fractional Sobolev Capacities and Volume Growth (`arXiv:2610.24752`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Angha Agarwal, *"Sharp Capacity Estimates and Volume Growth for Fractional Sobolev Spaces"* (`arXiv:2610.24752`), together with the reusable library prerequisite `PaperLib/Analysis/MetricMeasure/ReverseDoubling.lean`.

## Formalization Notes

This document records local statement discrepancies identified while formalizing Angha Agarwal, *"Sharp Capacity Estimates and Volume Growth for Fractional Sobolev Spaces"* (`arXiv:2610.24752`, `main.tex`) in Lean 4 under standard Lean axioms. For each item below, `Papers/arxiv_2610_24752/ErrataAndWitnesses.lean` provides a verified counterexample theorem on an intended-domain metric measure space (`(ℝ, volume)` or `(EuclideanSpace ℝ (Fin n), volume)`), and the main development formalizes the amended statement together with all downstream results.

### 1. `Lemma 2.2(iii)` (`median prps`, `main.tex:594-598`)

- **Source statement**: For measurable sets $E, F \subset X$ of finite positive measure and $u \in L^0(X)$, `main.tex:596` prints
  $$|m_u(E) - m_u(F)|^p \le 2^{1 + p/q} \fint_E \left(\fint_F \frac{|u(x) - u(y)|^q}{d(x, y)^{sq} \mu(B(x, d(x, y)))}\, d\mu(y)\right)^{p/q} d\mu(x).$$
- **Note**: Retaining the kernel denominator $d(x, y)^{sq} \mu(B(x, d(x, y)))$ inside the double average makes the right-hand side depend on the separation between $E$ and $F$ and fails when $E$ and $F$ are far apart. Notice that the paper's subsequent proof of Lemma 3.1 (`main.tex:938-939`) first applies the unweighted median oscillation inequality without the denominator (matching the cited references `[HeKoTu]` and `[AnPeKa]`) and only then inserts $d(x, y)^{sq} \mu(B(x, d(x, y))) \lesssim (2^i r)^{sq} \mu(B_i)$ on adjacent dyadic shells.
- **Counterexample theorem**: `Papers.arxiv_2610_24752.erratum_median_sub_median_literal_false` instantiates `(ℝ, volume)` with `E = Ioo 0 1`, `F = Ioo 10 11`, `u = E.indicator 1`, `s = 1 / 2`, `p = 2`, `q = 2`, giving LHS $= 1$ and RHS $\le 4 / 162 < 1$.
- **Amended formalization**: `Papers.arxiv_2610_24752.median_sub_median_pow_le_of_ne_top` and `Papers.arxiv_2610_24752.median_sub_median_pow_le_top` (`Prelims.lean`) state the unweighted inequality without the kernel denominator.

### 2. Dyadic Tail Condition `(D2)` at `q = ∞` (`main.tex:1111-1115`)

- **Source statement**: In `(D2)` (`main.tex:1113-1115`),
  $$\sum_{j = j_0}^N \frac{\mu(B(O, 2^j r))^{1 - p/q}}{(2^j r)^{sp}} \le C_{\mathrm{DT}}^{1/q} \frac{\mu(B(O, 2^{j_0} r))^{1 - p/q}}{(2^{j_0} r)^{sp}},$$
  line 1115 specifies *"where $C_{\mathrm{DT}}^{1/q} = 1$ when $q = \infty$."*
- **Note**: With $C_{\mathrm{DT}}^{1/\infty} = 1$, the sum over $j \ge j_0$ would be bounded by $1$ times its $j = j_0$ summand alone, which fails whenever even one term $j > j_0$ is strictly positive (in particular, on every unbounded open-positive doubling space).
- **Counterexample theorem**: `Papers.arxiv_2610_24752.erratum_dyadicTail_top_coeff_one_false` demonstrates on `(ℝ, volume)` at `O = 0, s = 3 / 4, p = 2, r = 1, j₀ = 1` that `(D1)` converges (`dyadicSum < ⊤`) and repaired `(D2)` holds for a finite constant `C_DT ≥ 1`, while the coefficient-`1` inequality fails because the `j = 2` summand is strictly positive.
- **Amended formalization**: `Papers.arxiv_2610_24752.HasDyadicTail` (`Defs.lean`) uses a uniform factor `ENNReal.ofReal C_DT` (`C_DT ≥ 1`) across all $0 < q \le \infty$, matching both Euclidean spaces (`hasDyadicTail_volume_euclidean`) and the $q \le p$ case (`hasDyadicTail_inv_one_sub_of_ge`). Note also that the upper summation index `N = ⌈log₂(diam X)⌉` in `main.tex:1111` is formulated uniformly for bounded and unbounded spaces and arbitrary $r > 0$ via `ENNReal.ofReal ((2 : ℝ) ^ j * r) ≤ ediam (univ : Set X)`.

### 3. Reverse `η`-Annular Decay Range (`main.tex:1695, 1710`)

- **Source statement**: Line 1689 defines upper $\eta$-annular decay on all $r > 0$ and $0 \le \delta_1 \le \delta_2 \le 1$, and line 1695 states that $\mu$ satisfies the reverse $\eta$-annular decay property *"if the same shells satisfy the inequalities with $c_A^{-1}$ in place of $c_A$ and $\ge$ in place of $\le$."* Line 1710 states that Lebesgue measure on $\mathbb{R}^n$ satisfies this with $\eta = 1$.
- **Note**: On $\mathbb{R}^n$ for $n \ge 2$, taking $\delta_2 = 1$ and $\delta_1 = 1 - \varepsilon$ collapses the inner ball $B_{r - \delta_2 r} = \emptyset$, so $\mu(B_{\varepsilon r}) / \mu(B_r) = \varepsilon^n$, which violates $c_A^{-1} \varepsilon$ as $\varepsilon \to 0^+$. Only a neighborhood of the sphere $\partial B_r$ (such as $0 \le \delta_1 \le \delta_2 \le 1/2$) satisfies linear ($\eta = 1$) reverse decay and is needed for thin-annulus lower bounds.
- **Counterexample theorem**: `Papers.arxiv_2610_24752.erratum_reverseAnnularDecay_full_unit_false_euclidean_two` proves on `(EuclideanSpace ℝ (Fin 2), volume)` at `O = 0, η = 1` that the full-$[0, 1]$ reverse decay inequality fails for every constant $c_A \ge 1$ at $r = 1$, $\delta_2 = 1$, $\delta_1 = 1 - (2 c_A)^{-1}$.
- **Amended formalization**: `Papers.arxiv_2610_24752.HasReverseAnnularDecay` (`Defs.lean`) restricts the shell parameters to $0 \le \delta_1 \le \delta_2 \le 1/2$, which holds on `EuclideanSpace ℝ (Fin n)` for every $n \ge 1$ with $\eta = 1$ and $c_A = 2^{n-1}$ (`hasReverseAnnularDecay_volume_euclidean`) and implies the full outer-shell estimate `HasReverseAnnularDecay.measure_ball_add_diff_ge` needed for `Theorem 4.4`.

### 4. `Corollary 1.3(iii)` (`main.tex:444`) and Thin-Annuli `Corollary 4.6` (`main.tex:1839-1841`)

- **Source statements**:
  - `Corollary 1.3(iii)` (`main.tex:444`): *"If $sp = s'p'$ and $0 < q, q' \le \infty$, then $\mathrm{cap}_{s,p,q}(B_r, B_R) \simeq \mathrm{cap}_{s',p',q'}(B_r, B_R) \simeq \mathrm{cap}_{s,p,p}(B_r, B_R)$."*
  - Thin-annuli `Corollary 4.6` (`main.tex:1839-1841`): *"Under the assumptions of Theorem 4.4, if $sp = s'p'$ and $0 < q, q' \le \infty$, then $\mathrm{cap}_{s,p,q}(B_r, B_{r+\varepsilon r}) \simeq \mathrm{cap}_{s',p',q'}(B_r, B_{r+\varepsilon r}) \simeq \mathrm{cap}_{s,p,p}(B_r, B_{r+\varepsilon r})$."*
- **Discrepancy (a — across $p \neq p'$ in fat annuli)**: In `Theorem 1.1` for $p > 1$, the fat-annulus capacity scales as
  $$\left(\int_r^R \left(\frac{\hat{r}^{sp}}{\mu(B_{\hat{r}})}\right)^{\frac{1}{p-1}} \frac{d\hat{r}}{\hat{r}}\right)^{1-p},$$
  which depends directly on the outer exponent $1 - p$ even when $sp = s'p'$ is held fixed.
  - **Counterexample theorem (a)**: `Papers.arxiv_2610_24752.erratum_cor13_iii_unconditional_p_false` proves on `(ℝ, volume)` that for $(s, p, q) = (1/2, 2, 2)$ and $(s', p', q') = (1/3, 3, 3)$ (so $sp = s'p' = 1$, $q \le p$, and $q' \le p'$), the two capacities behave as $(\log(1/r))^{-1}$ and $(\log(1/r))^{-2}$ as $r = e^{-N} \to 0^+$ with $R = 1$, violating uniform two-sided comparability.
- **Discrepancy (b — missing `(D2)` hypothesis for $q'$)**: In both `Corollary 1.3(iii)` and the thin-annuli `Corollary 4.6` (`main.tex:1839-1841`), the assumptions of `Theorem 1.1` / `Theorem 4.4` only enforce `(D2)` for $(s, p, q)$, leaving $(s', p', q')$ unconstrained when $p' < q'$. When `(D1)`/`(D2)` fails for $(s', p', q')$, $\mathrm{cap}_{s',p',q'}$ is $\infty$ while $\mathrm{cap}_{s,p,q}$ is finite.
  - **Counterexample theorem (b)**: `Papers.arxiv_2610_24752.erratum_thin_cor_missing_d2_false` proves on `(EuclideanSpace ℝ (Fin 1), volume)` at $O = 0$, $(s, p, q) = (1/2, 2, 2)$, $(s', p', q') = (1/2, 2, \infty)$ that $\mathrm{cap}_{1/2,2,2} < \infty$ while $\mathrm{cap}_{1/2,2,\infty} = \infty$ on both thin (`B_1, B_{3/2}`) and fat (`B_1, B_2`) annuli.
- **Amended formalization**:
  - `FatAnnuliMain.lean` establishes `relCap_fat_annulus_equiv_fixed_exponent` (fixed $(s, p)$, arbitrary $0 < q, q' \le \infty$ satisfying `(D2)` when needed) and `relCap_fat_annulus_equiv_of_le_one` ($0 < p, p' \le 1$ with $sp = s'p'$ and `(D2)` when needed).
  - `ThinAnnuli.lean` establishes `relCap_thin_annulus_equiv_of_subcritical` ($sp = s'p' < \eta$, uniform in $0 < \varepsilon < 1$) and `relCap_thin_annulus_equiv_of_eps_ge` ($\eta \le sp = s'p'$, fixed $0 < \varepsilon_0 \le \varepsilon < 1$), each with explicit `(D2)` hypotheses on both $(s, p, q)$ and $(s', p', q')$.

### 5. `Corollary 4.9` (`ind_thin annuli`, `main.tex:1923-1929`) without `sp < η`

- **Source statement**: `Corollary 4.9` states *"Under the assumptions of Theorem 4.4, we have $\mathrm{cap}_{s,p,q}(B_r, B_{r+\varepsilon r}) \simeq [\mathbf{1}_{B_r}]_{W^s_{p,q}(X)}^p$."*
- **Note**: Without the subcriticality hypothesis $sp < \eta$ (from `Lemma 4.7`), `Theorem 4.4` also applies in the critical/supercritical regime $sp \ge \eta$, where the capacity of $(B_r, B_{r+\varepsilon r})$ is finite for fixed $0 < \varepsilon < 1$, whereas $[\mathbf{1}_{B_r}]_{W^s_{p,q}(X)}^p = \infty$.
- **Counterexample theorem**: `Papers.arxiv_2610_24752.erratum_cor48_supercritical_false` proves on `(EuclideanSpace ℝ (Fin 1), volume)` at $O = 0$, $\eta = 1$, $c_A = 1$, $r = 1$, $\varepsilon = 1/2$, $s = 1/2$, $p = 2$, $q = 2$ (so $sp = 1 = \eta$ and all assumptions of `Theorem 4.4` hold) that $\mathrm{cap}_{1/2,2,2}(B_1, B_{3/2}) < \infty$ while $[\mathbf{1}_{B_1}]_{W^{1/2}_{2,2}(\mathbb{R})}^2 = \infty$.
- **Amended formalization**: `Papers.arxiv_2610_24752.relCap_thin_annulus_equiv_indicator` and `relCap_thin_annulus_equiv_indicator_of_le` (`IndicatorAndEuclidean.lean`) add the explicit subcriticality hypothesis `s * p < η`.

## Source & Attribution

- **Title**: *Sharp Capacity Estimates and Volume Growth for Fractional Sobolev Spaces*
- **Author(s)**: Angha Agarwal
- **Copyright**: Copyright © 2026 Angha Agarwal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24752 (`arXiv:2610.24752v2`, v1); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, lemma, theorem, corollary, and mathematical remark in `main.tex` is formalized inside `namespace Papers.arxiv_2610_24752` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars.
- Five local statement discrepancies (six verified counterexamples on `(ℝ, volume)` and `(EuclideanSpace ℝ (Fin n), volume)`) were identified and amended in the formalization; all counterexample theorems and amended statements are proved under standard Lean axioms and documented in [Formalization Notes](#formalization-notes).
- Concrete joint non-vacuity witnesses (`joint_hypotheses_witness_euclidean_two` for $p > 1$ in $\mathbb{R}^2$ and `joint_hypotheses_witness_euclidean_one` for $p \le 1$ in $\mathbb{R}^1$) verify that all metric-measure, doubling, reverse-doubling, length-space, upper/reverse annular decay, dyadic tail `(D2)`, unboundedness, and subcriticality hypotheses hold simultaneously on intended-domain carriers.

## Correspondence to Paper

| Paper Item (`main.tex`) | Lean Declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| Doubling & reverse doubling (Section 2: doubling, reverse doubling, iterated doubling/reverse doubling, and annular shell equivalence) | `MeasureTheory.IsDoublingMeasureWith`, `IsReverseDoublingMeasureWith`, `.exists_iterated_ball_lower_bound`, `.exists_iterated_bound`, `.measure_annulus_ge` | `PaperLib/Analysis/MetricMeasure/ReverseDoubling.lean` | Reusable metric-measure foundation |
| $\dot{W}^s_{p,q}(X)$, `Definition 2.1` (relative capacity), medians | `fracKernel`, `fracInner`, `fracEnergy`, `inWspq`, `IsCapAdmissible`, `relCap`, `globalCap`, `median`, `dyadicSum`, `HasDyadicTail`, `HasUpperAnnularDecay`, `HasReverseAnnularDecay` | `Defs.lean` | Repaired `(D2)` at `q = ⊤` and repaired reverse annular decay `δ₂ ≤ 1/2` |
| Subadditivity inequality for $p \le 1$ (Section 2) & `Lemma 2.2(i)–(iii)` (`median prps`) | `ennreal_rpow_sum_le_sum_rpow`, `median_mono_ae`, `median_abs_rpow_le`, `median_sub_median_pow_le_of_ne_top`, `median_sub_median_pow_le_top` | `Prelims.lean` | Repaired `Lemma 2.2(iii)` (see `## Formalization Notes`) |
| `Lemma 2.3` (`Lemma 8.1`) | `integral_rpow_ball_div_le_of_doubling`, `integral_rpow_ball_div_ge_of_doubling` | `Prelims.lean` | Delegates to `ReverseDoubling.lean` |
| `Lemma 2.4` (`Lip func`) | `exists_lintegral_fracKernel_le_of_lipschitz`, `exists_fracInner_le_of_lipschitz` | `Lipschitz.lean` | Covers all `0 < q ≤ ∞` (`0 ≤ L`) |
| `Lemma 2.5` (`discrete weighted Hardy`) | `discrete_weighted_hardy_fin`, `discrete_weighted_hardy_ennreal_fin`, `discrete_weighted_hardy_ennreal_tsum` | `Hardy.lean` | Finite-cutoff real/`ℝ≥0∞` and series forms |
| Euclidean volume growth, annular decay, `(D1)`/`(D2)` remark | `ediam_univ_euclidean_eq_top`, `isDoublingMeasureWith_volume_euclidean`, `isReverseDoublingMeasureWith_volume_euclidean`, `hasUpperAnnularDecay_volume_euclidean`, `hasReverseAnnularDecay_volume_euclidean`, `hasDyadicTail_volume_euclidean`, `dyadicSum_volume_euclidean_eq_top` | `EuclideanMeasure.lean` | `EuclideanSpace ℝ (Fin n)` (`n ≠ 0`) |
| `Lemma 3.1` (`UB capacity_ball`), `Remark 3.2` (`Icc (-R) R`), `Corollary 3.3` (`lem0_4.9.26`) | `relCap_ball_ge_of_doubling_reverseDoubling`, `relCap_Icc_eq_zero`, `relCap_ball_two_mul_ge` | `FatAnnuliLower.lean` | Covers `1 < p`, `p ≤ 1`, and `0 < q ≤ ∞` |
| `(D1)`/`(D2)` sufficiency remarks, `Lemma 3.5` (`necessary condition`), `Lemma 3.8` (`lem0_6.9`), `Corollary 3.9` (`ps<1`) | `dyadicSum_lt_top_of_ge`, `hasDyadicTail_inv_one_sub_of_ge`, `hasDyadicTail_of_doubling_exponent`, `fracEnergy_eq_top_of_dyadicSum_eq_top`, `not_inWspq_of_dyadicSum_eq_top`, `relCap_ball_two_mul_le`, `relCap_ball_le_iInf` | `FatAnnuliUpper.lean` | Uniform for `0 < q ≤ ∞` |
| `Theorem 3.10` (`thm0_1.9`) | `relCap_ball_dyadic_iterative_le` | `FatAnnuliIterative.lean` (+ `FatAnnuli{CombHardy,DyadicSetup,DiagUpper,LowerTerms}.lean`) | Iterative dyadic upper bound for `1 < p` |
| `Theorem 1.1` (`sharp capacity estimate annuli`) | `relCap_fat_annulus_two_sided`, `relCap_fat_annulus_two_sided_of_le` | `FatAnnuliMain.lean` | Two-sided fat-annulus estimates |
| `Corollary 1.3(i)–(iii)` (`prop0_13.9`) & thin-annulus `Remark` | `relCap_singleton_eq_zero_of_one_lt`, `relCap_singleton_eq_zero_of_le_one`, `globalCap_eq_zero_of_one_lt`, `globalCap_eq_zero_of_le_one`, `relCap_fat_annulus_equiv_fixed_exponent`, `relCap_fat_annulus_equiv_of_le_one` | `FatAnnuliMain.lean` | Non-totalized `ℝ≥0∞` equivalences + repaired `(iii)` |
| `Lemma 4.1`, `Remark 4.2`, `Lemma 4.3`, `Theorem 4.4`, `Remark 4.5`, thin-annuli `Corollary 4.6` | `relCap_thin_annulus_ge`, `exists_ball_subset_inter_of_isLengthSpace`, `relCap_thin_annulus_le`, `relCap_thin_annulus_two_sided`, `relCap_thin_annulus_two_sided_of_isLengthSpace`, `relCap_thin_annulus_pos_and_lt_top_of_subcritical`, `relCap_thin_annulus_tendsto_top`, `relCap_thin_annulus_tendsto_top_of_isLengthSpace`, `relCap_thin_annulus_equiv_of_subcritical`, `relCap_thin_annulus_equiv_of_eps_ge` | `ThinAnnuli.lean` | Sharp subcritical (`s * p < η`) and critical/supercritical (`η ≤ s * p`) blowup |
| `Remark 4.2` (connected non-length counterexample) | `remark_4_2_connected_counterexample` | `RemarkCounterexample.lean` | Doubling + reverse-doubling connected space |
| `Lemma 4.7` (`lem0_6.10`) | `fracEnergy_indicator_ball_le`, `fracEnergy_indicator_ball_le_of_le`, `inWspq_indicator_ball` | `IndicatorEnergy.lean` | Ball-indicator energy bound for `s * p < η` |
| `Corollary 4.8` (`ind_fat annuli`), `Corollary 4.9` (`ind_thin annuli`), `Corollary 1.2` (`coro_14.9`) | `fracEnergy_indicator_ball_two_sided`, `relCap_fat_annulus_equiv_indicator`, `relCap_thin_annulus_equiv_indicator`, `relCap_euclidean_fat_and_thin_equiv_indicator` | `IndicatorAndEuclidean.lean` | Includes Borel measurability of `r' ↦ fracEnergy (1_{B_{r'}})` under `OpensMeasurableSpace` |
| Joint non-vacuity & statement-discrepancy counterexamples | `joint_hypotheses_witness_euclidean_two`, `joint_hypotheses_witness_euclidean_one`, `erratum_*` | `ErrataAndWitnesses.lean` | 2 joint witnesses + 6 counterexamples |

## Module Structure

- [Papers/arxiv_2610_24752.lean](Papers/arxiv_2610_24752/): top-level umbrella importing all modules below.
- [Defs.lean](Papers/arxiv_2610_24752/Defs.lean): energies, capacities, medians, `(D1)`/`(D2)`, and annular decay predicates.
- [Prelims.lean](Papers/arxiv_2610_24752/Prelims.lean): power inequalities, median lemmas, and scale integrals.
- [Lipschitz.lean](Papers/arxiv_2610_24752/Lipschitz.lean): bounded Lipschitz inner bound (`Lemma 2.4`).
- [Hardy.lean](Papers/arxiv_2610_24752/Hardy.lean): discrete weighted Hardy inequality (`Lemma 2.5`).
- [EuclideanMeasure.lean](Papers/arxiv_2610_24752/EuclideanMeasure.lean): metric-measure properties of Lebesgue measure on $\mathbb{R}^n$.
- [FatAnnuliLower.lean](Papers/arxiv_2610_24752/FatAnnuliLower.lean): lower bounds (`Lemma 3.1`, `Corollary 3.3`, `Icc (-R) R` remark).
- [FatAnnuliUpper.lean](Papers/arxiv_2610_24752/FatAnnuliUpper.lean): `(D1)` necessity (`Lemma 3.5`) and upper bounds (`Lemma 3.8`, `Corollary 3.9`).
- [FatAnnuliCombHardy.lean](Papers/arxiv_2610_24752/FatAnnuliCombHardy.lean), [FatAnnuliDyadicSetup.lean](Papers/arxiv_2610_24752/FatAnnuliDyadicSetup.lean), [FatAnnuliDiagUpper.lean](Papers/arxiv_2610_24752/FatAnnuliDiagUpper.lean), [FatAnnuliLowerTerms.lean](Papers/arxiv_2610_24752/FatAnnuliLowerTerms.lean), [FatAnnuliIterative.lean](Papers/arxiv_2610_24752/FatAnnuliIterative.lean): iterative dyadic upper estimate (`Theorem 3.10`).
- [ThinAnnuli.lean](Papers/arxiv_2610_24752/ThinAnnuli.lean): thin-annulus capacity theory (`Lemma 4.1` through `Theorem 4.4`, `Remark 4.5`, and `Corollary 4.6`).
- [FatAnnuliMain.lean](Papers/arxiv_2610_24752/FatAnnuliMain.lean): `Theorem 1.1` and `Corollary 1.3(i)–(iii)`.
- [IndicatorEnergy.lean](Papers/arxiv_2610_24752/IndicatorEnergy.lean): indicator-ball energy bound (`Lemma 4.7`).
- [IndicatorAndEuclidean.lean](Papers/arxiv_2610_24752/IndicatorAndEuclidean.lean): indicator capacity characterizations (`Corollary 4.8`, `Corollary 4.9`, `Corollary 1.2`).
- [ErrataAndWitnesses.lean](Papers/arxiv_2610_24752/ErrataAndWitnesses.lean): intended-domain non-vacuity witnesses and formalization notes counterexamples.
- [RemarkCounterexample.lean](Papers/arxiv_2610_24752/RemarkCounterexample.lean): connected non-length metric measure space counterexample (`Remark 4.2`).
- [../../PaperLib/Analysis/MetricMeasure/ReverseDoubling.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/MetricMeasure/ReverseDoubling.lean): paper-independent reverse-doubling and scale-integral library module.

## Verification Commands

```bash
lake build PaperLib.Analysis.MetricMeasure.ReverseDoubling
lake exe runLinter --no-build PaperLib.Analysis.MetricMeasure.ReverseDoubling
lake exe module-system Papers.arxiv_2610_24752 PaperLib.Analysis.MetricMeasure.ReverseDoubling
lake exe axioms --module Papers.arxiv_2610_24752 PaperLib.Analysis.MetricMeasure.ReverseDoubling
```
