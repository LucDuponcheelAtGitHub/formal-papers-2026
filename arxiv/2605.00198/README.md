# Fast Convergence for Weighted Least Squares Estimates (`arXiv:2605.00198`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Andrey Sarantsev, *Fast Convergence for Weighted Least Squares
Estimates* (`arXiv:2605.00198v3`, 2026; compiled source `sts-review.tex`).

## Formalization Notes

### Statement Notes and Formalization Discrepancies (`arXiv:2605.00198`)

This document records mathematical discrepancies found while formalizing Andrey Sarantsev,
*Fast Convergence for Weighted Least Squares Estimates* (`arXiv:2605.00198v3`, 2026; source
file `sts-review.tex`). Every item below concerns a compiled
statement or derivation in the source preprint under its standing assumptions, and each is backed
by a compiling Lean 4 counterexample (and, where applicable, an amended theorem) under standard
Lean axioms in `Papers/arxiv_2605_00198/ErrataCounterexamples.lean`,
`Papers/arxiv_2605_00198/RatesAndErrata.lean`, and `Papers/arxiv_2605_00198/MainTheorems.lean`.

1. **Theorem 1(A) limit distribution (Eq. (14), `sts-review.tex:286`)**
   - **Source statement**: For `Z ~ N(0, 1)`, `β ∈ (0, 1)`, and `V ~ N(0, 1)` independent of
     `U_β`, Eq. (14) states `√B(n) · (μ̂_n - μ) →^d U_β V`.
   - **Discrepancy and repair**: From Lemma 1 (Eq. (7)) and Section 6.1 (Eq. (26),
     `μ̂_n - μ = V / √S(n)`) together with Eq. (27) (`S(n) / B(n) →^d U_β`), substituting
     `S(n) ≈ B(n) U_β` yields `√B(n) · (μ̂_n - μ) = V / √(S(n) / B(n)) →^d V / √U_β` rather than
     `U_β V`. In `ErrataCounterexamples.lean`, `counterexample_thm_main_partA_wrong_factor` proves
     at `β = 1/2` that `(V / √U_{1/2})^2` is integrable while `(U_{1/2} V)^2` is not (since
     `E[U_{1/2}] = ∞`), so `U_{1/2} V` and `V / √U_{1/2}` do not share the same law, and
     `counterexample_thm_main_partA_wrong_factor_tendsto` refutes
     `TendstoInDistribution` to `U_{1/2} V` on an explicit i.i.d. Weibull(1/2) Gaussian
     variance-mixture model. The amended Theorem 1(A) is proved in `MainTheorems.lean` as
     `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub` and
     `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_prod`.
   - **Note on Theorem 1(B) (Eq. (15), `sts-review.tex:289`)**: Theorem 1(B) invokes
     Assumption 4 (`E[1/W] = ∞`), which is mathematically unnecessary because
     `S(n) / A(n) →^p 1` (Eq. (28)) holds for all `G` regularly varying of index `1` at `0⁺`,
     just as in Theorem 2(B). Accordingly, `tendstoInDistribution_sqrt_scaleA_mul_wlsEstimate_sub`
     omits the redundant hypothesis.

2. **Sign of the Gaussian score function (`sts-review.tex:146`)**
   - **Source statement**: Section 3.2 writes `s(x, w, μ) = ∂/∂μ ln g(x, w, μ) = -(x - μ) / w`.
   - **Discrepancy and repair**: Because `ln g(x, w, μ) = ln(g_W(w) / √(2π w)) - (x - μ)^2 / (2w)`,
     differentiating with respect to `μ` gives `+(x - μ) / w`. In `ErrataCounterexamples.lean`,
     `counterexample_scoreGaussian_sign` evaluates at `(x = 1, w = 1, μ = 0)` with
     `TauCeti.Probability.weibullPDFReal 1 1` and `gaussianPDFReal 0 1`, showing the derivative
     is `1 ≠ -1`. The signed score is formalized as `scoreGaussian` in `Defs.lean` with exact
     derivative lemma `hasDerivAt_log_jointDensity_gaussian` (Fisher information `E[s^2]` is
     unaffected).

3. **Square of the general score function (Eq. (22), `sts-review.tex:401`)**
   - **Source statement**: In the proof of Lemma 3, Eq. (22) writes
     `s^2(X, W, μ) = -W^{-1/2} (ln g_Z)'(Z)`.
   - **Discrepancy and repair**: Squaring `s(x, w, μ) = -w^{-1/2} (ln g_Z)'((x - μ)/√w)` gives
     `s^2(X, W, μ) = W^{-1} ((ln g_Z)'(Z))^2`. In `ErrataCounterexamples.lean`,
     `counterexample_scoreGeneral_sq` verifies for `g_Z = gaussianPDFReal 0 1` at
     `(Z = -1, W = 1, μ = 0, X = -1)` that `(scoreGeneral g_Z (-1) 1 0)^2 = 1` whereas
     `-(√1)⁻¹ * (log g_Z)'(-1) = -1` (at `Z = 1, W = 1`, both expressions evaluate to `1`).
     Line 403 of `sts-review.tex` already uses the corrected squared factor
     `E[1/W] · E[((ln g_Z)'(Z))^2]`, formalized in `fisherInfoENN_eq_lintegral` and
     `fisherInfoENN_eq_top`.

4. **Continuity and boundedness of the marginal density of `X` (`sts-review.tex:72, 132`)**
   - **Source statement**: Line 72 writes that `X` has a continuous Lebesgue density
     `g_X : (0, ∞) → (0, ∞)` (domain typo for `ℝ`), and line 132 states that the marginal
     density of `X` has no singularities.
   - **Discrepancy and counterexample**: When `W` has small-`w` concentration with `β ≤ 1/2` (so
     `E[W^{-1/2}] = ∞`), the marginal density integral at `x = μ` diverges. In
     `ErrataCounterexamples.lean`, `counterexample_marginal_density_unbounded` establishes for
     `W ~ Weibull(1/2)` (`TauCeti.Probability.weibullPDFReal (1 / 2) 1`) and `Z ~ N(0, 1)` that
     `∫_{(0, ∞)} g(μ, w; μ) dw = +∞` and that no function continuous at `μ` can serve as a
     Lebesgue density of `X`.

5. **Boundary example for `β = 1` and `E[1/W] < ∞` (`sts-review.tex:238`, Lemma 2(A))**
   - **Source statement**: Proof of Lemma 2(A) asserts that `G(u) = u ln^γ u` on `0 ≤ u ≤ c` with
     `γ > 1` yields `E[1/W] < ∞`.
   - **Discrepancy and repair**: For `u → 0⁺`, `G(1/u) ~ u⁻¹ (ln u)^γ` has divergent integral
     `∫^∞ u⁻¹ (ln u)^γ du = ∞` whenever `γ ≥ -1` (in particular for `γ > 1`), whereas convergence
     requires `γ < -1`. In `RatesAndErrata.lean`,
     `expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp` proves the full equivalence
     `E[1/W] = ∞ ↔ -1 ≤ γ` when `cdfW gW u ~ c u |log u|^γ`, and in
     `ErrataCounterexamples.lean`, `counterexample_beta_one_log_gamma_gt_one` constructs a smooth
     positive density satisfying `HasLaw (Z 0) (gaussianReal 0 1) P`, `IsBasicAssumption`, and
     `IsIidSample` with `cdfW gW u ~ u |log u|^2` (`γ = 2 > 1`) and proves `E[1/W] = ∞`. A valid
     `β = 1` witness with `E[1/W] < ∞` is also constructed in `RegularVariationAux.lean`
     (`exists_beta_one_expInvWENN_ne_top`) via `G(u) = 1 - exp(-u / (2 + (log(1 + u⁻¹))^2))`.

6. **Section 5 inverse-rate construction (`sts-review.tex:445-448`, Lemma 5)**
   - **Source statement**: Claims that for `β ∈ (0, 1)` and any regularly varying function
     `C(t) > 0` at infinity with index `α > 0.5` and `C' > 0` everywhere, defining `F(C^2(t)) = t`
     and `G(u) = 1 / F(1/u)` gives `B(t) = C(t)` with `β = 1/(2α) ∈ (1/2, 1)`.
   - **Discrepancies and repair**: Using the everywhere-positive, everywhere-strictly-increasing
     smooth function `f(t) = √(t^2 + 1) + t ~ 2t`, `counterexample_sec5_lemma_rate_vs_B` in
     `ErrataCounterexamples.lean` documents three obstructions:
     1. Defining `F` from `C^2` yields `√B(t) = C(t)` rather than `B(t) = C(t)`; for instance
        `C(t) = f(t)^{3/4}` satisfies `0 < C(t)` and `0 < C'(t)` for all `t : ℝ` and has
        regular-variation index `3/4 > 1/2`, yet `scaleB gW` has index `1/β > 1` for
        `β ∈ (0, 1)` and cannot equal `f(t)^{3/4}` eventually.
     2. Boundary conditions `C(1⁺) = 0` and `C(∞) = ∞` are required because `B(1⁺) = 0` and
        `B(∞) = ∞`; for `C(t) = f(t)` (`0 < C(t)`, `0 < C'(t)` for all `t : ℝ`, index
        `1 > 1/2`), neither `√B(t) = f(t)` nor `B(t) = f(t)` can hold for `t > 1`.
     3. The relation `β = 1/(2α) ∈ (1/2, 1)` requires `α ∈ (1/2, 1)` rather than `α > 1/2`; for
        `C(t) = f(t)^2` (`0 < C(t)`, `0 < C'(t)` for all `t : ℝ`, index `α = 2`),
        `β = 1/(2α) = 1/4 ∉ (1/2, 1)`.
     The repaired construction (`exists_cdfW_scaleB_eq_sq` in `RatesAndErrata.lean`) assumes
     `C(1⁺) = 0`, `C(∞) = ∞`, continuous `C' > 0` on `(1, ∞)`, and `α > 1/2`, concluding
     `β = 1/(2α) ∈ (0, 1)` and `√B(t) = C(t)` for all `t > 1`.

7. **Section 5 logarithmic exponent regime for `β = 1` (`sts-review.tex:480, 496`)**
   - **Source statement**: Line 480 states that for `G(u) ~ const · u |ln u|^γ`, Assumption 4
     (`E[1/W] = ∞`) holds iff `γ ≤ -1`, and Example 3 (`sts-review.tex:496-508`) considers
     `γ < -1` with `G(u) ~ const · u^β |ln u|^{-γ}` and writes
     `A(t) ~ const · t (ln t)^{1+γ}`, giving convergence rate `t^{1/2} (ln t)^b` with
     `b = (1+γ)/2 > 0`.
   - **Discrepancy and repair**: For `G(u) ~ c u |ln u|^γ`, `E[1/W] = ∞` holds iff `γ ≥ -1`
     (`expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp` in `RatesAndErrata.lean`), while
     `γ < -1` yields `E[1/W] < ∞` (Lemma 4's `√n`-CLT regime). Moreover, the positive-power
     logarithmic enhancement `(ln t)^{(1+γ)/2}` in Example 3 requires `γ > -1` (together with
     the positive exponent `|ln u|^γ` at `β = 1` rather than `|ln u|^{-γ}`). In
     `ErrataCounterexamples.lean`, `counterexample_gamma_lt_neg_one_finite_exp` constructs a smooth
     positive density with `cdfW gW u ~ u |log u|^{-2}` (`γ = -2 < -1`) and proves
     `expInvWENN P (W 0) ≠ ⊤`. The repaired asymptotics of Example 3 are proved for `γ > -1` in
     `example3_truncIntegralW_asymp`, `example3_scaleB_asymp`, `example3_scaleA_asymp`, and
     `example3_sqrt_scaleA_asymp`.

## Source & Attribution

- **Title**: *Fast Convergence for Weighted Least Squares Estimates*
- **Author(s)**: Andrey Sarantsev
- **Copyright**: Copyright © 2026 Andrey Sarantsev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00198 (`arXiv:2605.00198v3`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every standing definition, assumption, intermediate lemma, Fisher-information identity, limit
theorem, Section 5 example and realizability construction, and main theorem of `arXiv:2605.00198`
(`sts-review.tex`) is formalized and proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms.

Notable formalization details and repairs (full derivations and compiling counterexamples appear
in [Formalization Notes](#formalization-notes)):

- **Amended Theorem 1(A) limit (Theorem 1(A), Eq. (14))**:
  `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub` (and `_prod`) proves weak convergence
  `√B(n) · (μ̂_n - μ) →^d V / √U_β` rather than `U_β V` (`sts-review.tex:286`).
- **Generalized Theorem 1(B) (Theorem 1(B), Eq. (15))**:
  `tendstoInDistribution_sqrt_scaleA_mul_wlsEstimate_sub` proves `√A(n) · (μ̂_n - μ) →^d V`
  without the redundant Assumption 4 (`E[1/W] = ∞`) stated at `sts-review.tex:289`.
- **Repaired Lemma 5, Example 3, and `β = 1` criterion**: `exists_cdfW_scaleB_eq_sq`
  constructs models with `√B(t) = C(t)` under boundary conditions `C(1⁺) = 0`, `C(∞) = ∞`,
  `expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp` proves `E[1/W] = ∞ ↔ -1 ≤ γ` when
  `G(u) ~ c u |log u|^γ`, and `example3_*` proves the `γ > -1` logarithmic scaling rates
  (`sts-review.tex:445-448, 480, 496-508`).
- **Intended-domain witnesses & indexing**: Observations `X, W, Z : ℕ → Ω → ℝ` use `0`-based
  indexing (`Finset.range n`), and explicit i.i.d. witness constructions with `Z 0 ~ N(0, 1)`
  (`exists_weibull_iid_witness` built on `TauCeti.Probability.weibullMeasure`,
  `exists_beta_one_expInvWENN_eq_top`, `exists_beta_one_expInvWENN_ne_top`,
  `exists_cdfW_scaleB_eq_sq`, `exists_cdfW_asymp_rpow_mul_log_log`,
  `exists_cdfW_asymp_rpow_mul_log`, `exists_rate_rpow_mul_log`, `exists_rate_sqrt_mul_log`, and
  `exists_rate_iterated_log`) witness joint satisfiability of `IsBasicAssumption` and
  `IsIidSample` across all parameter regimes (`0 < β < 1`, `β = 1` with both `E[1/W] = ∞` and
  `E[1/W] < ∞`, and `β > 1`).
- **Informal background excluded**: Motivational remarks, cited literature comparisons in
  Sections 1–2 (`CasellaBerger`, `LOO`, `Litvinova`, `Han`, `Weinstein`, `BGGL`), and the
  textbook `Unif(0, θ)` illustration in Section 1.1 are prose exposition rather than original
  formalized claims.

## Module Map & Paper Correspondence

| Source Location | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| Top-level export | Re-exports all 8 modules below | `Papers/arxiv_2605_00198.lean` |
| Assumptions 1–2; Definition 1 (Eqs. (1)–(2)) | `IsBasicAssumption`, `IsIidSample`, `jointDensity`, `hasLaw_prodMk_varianceMixture` | `Defs.lean` |
| Scores, Fisher info, Eqs. (5)–(6), (16), (21), (26) | `scoreGaussian`, `scoreGeneral`, `fisherInfoENN`, `gaussianLogLikelihood`, `wlsObjective`, `invWeightSum`, `wlsEstimate` | `Defs.lean` |
| Weight measure, CDF, quantile inverse, `B(t)`, `A(t)`, Eqs. (10)–(11), `U_β` | `weightMeasure`, `cdfW`, `invCdfW`, `scaleB`, `truncIntegralW`, `scaleA`, `expInvWENN`, `expInvWENN_eq_lintegral_cdfW`, `stableSubLaw`, `laplaceTransform_stableSubLaw`, `exists_weibull_iid_witness` | `WeightsAndScales.lean` |
| WLS/MLE optimality, Lemma 1 (Eq. (7)), Eq. (17) | `wlsEstimate_unique_min_wlsObjective`, `wlsEstimate_unique_max_gaussianLogLikelihood`, `hasLaw_wlsEstimate_given_weights`, `condDistrib_wlsEstimate_ae_eq`, `hasLaw_and_indepFun_stdNormalScaleError`, `measureReal_abs_sub_ge_split` | `WlsAndFisher.lean` |
| Gaussian Fisher (Eq. (4)), Lemma 3, Lemma 4 | `scoreGaussian_sq`, `fisherInfoENN_gaussian_eq_expInvWENN`, `integral_sq_scoreGaussian_eq_integral_inv_W`, `integral_div_sq_eq_integral_inv_W`, `fisherInfoENN_eq_top`, `tendstoInDistribution_sqrt_mul_wlsEstimate_sub_of_expInvWENN_ne_top` | `WlsAndFisher.lean` |
| Lemma 2, Eqs. (27)–(28) | `expInvWENN_ne_top_of_gt_one`, `expInvWENN_eq_top_of_lt_one`, `exists_beta_one_expInvWENN_eq_top`, `exists_beta_one_expInvWENN_ne_top`, `isRegularlyVarying_scaleB`, `isRegularlyVarying_scaleA_of_beta_one`, `tendsto_scaleA_div_scaleB_atTop`, `tendstoInDistribution_invWeightSum_div_scaleB`, `tendstoInMeasure_invWeightSum_div_scaleA` | `RegularVariationAux.lean` |
| Lemma 5 (repaired), `β = 1` criterion, Examples 1–3 | `exists_cdfW_scaleB_eq_sq`, `expInvWENN_eq_top_iff_neg_one_le_of_cdfW_asymp`, `example1_*`, `example2_*`, `example3_*`, `scaleA_asymp_beta_one_*` | `RatesAndErrata.lean` |
| Section 5 density witnesses & rate realizability (`sts-review.tex:473, 508, 511`) | `exists_cdfW_asymp_rpow_mul_log_log`, `exists_cdfW_asymp_rpow_mul_log`, `exists_rate_rpow_mul_log`, `exists_rate_sqrt_mul_log`, `exists_rate_iterated_log` | `RateRealizability.lean` |
| Theorem 1 (Eqs. (14)–(15), repaired (A) & (B)) | `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub`, `tendstoInDistribution_sqrt_scaleB_mul_wlsEstimate_sub_prod`, `tendstoInDistribution_sqrt_scaleA_mul_wlsEstimate_sub` | `MainTheorems.lean` |
| Theorem 2 (`sts-review.tex:370` & tightness) | `tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_lt_one`, `tendsto_measureReal_sqrt_mul_wlsEstimate_sub_ge_of_beta_one`, `isTightMeasureSet_sqrt_scaleB_mul_wlsEstimate_sub`, `isTightMeasureSet_sqrt_scaleA_mul_wlsEstimate_sub` | `MainTheorems.lean` |
| Formalization notes counterexamples (`## Formalization Notes` #1–#7) | `counterexample_scoreGaussian_sign`, `counterexample_scoreGeneral_sq`, `counterexample_marginal_density_unbounded`, `counterexample_beta_one_log_gamma_gt_one`, `counterexample_thm_main_partA_wrong_factor`, `counterexample_thm_main_partA_wrong_factor_tendsto`, `counterexample_sec5_lemma_rate_vs_B`, `counterexample_gamma_lt_neg_one_finite_exp` | `ErrataCounterexamples.lean` |
