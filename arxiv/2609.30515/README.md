# Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary SIR model

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Daniel Gomez and Joshua B. Plotkin, *"Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary SIR model"*, `arXiv:2609.30515v1`.

## Formalization Notes

All entries below refer to the compiled source `arxiv-submission-01.tex` (`arXiv:2609.30515v1`). Each mathematical discrepancy is minor and locally repairable; counterexamples and amended forms are proved inside `namespace Papers.arxiv_2609_30515` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream equations in the paper remain unaffected.

### 1. Small-`m` Expansion Prefactor Sign and `R₀` Placement (`arxiv-submission-01.tex:770`)

### Source Claim

In Appendix B (`arxiv-submission-01.tex:770`), substituting the composite integrals from lines 762 and 766 into Eq. (20a) and expanding in powers of `m` is written as:

$$-\frac{m}{\mathcal{R}_0 c_{\mathrm{asy}}} \left( \frac{c_{\mathrm{asy}}}{\mathcal{R}_0 I_{\mathrm{asy}}}(\mathcal{R}_0 - w) - (1 - w)\mathcal{K}\!\left(\frac{\mathcal{R}_0 I_{\mathrm{asy}}}{c_{\mathrm{asy}}}\right) - c_{\mathrm{asy}} + \frac{I_{\mathrm{asy}} \sigma_{\mathrm{asy}}^2}{4\mathcal{R}_0} \right) - (1 - w)\frac{I_{\mathrm{asy}} \sigma_{\mathrm{asy}}^2}{4 c_{\mathrm{asy}}} + \mathrm{h.o.t.} = 0.$$

### Discrepancy and Adjusted formulation

Grouping the exact terms from
$$(1 - m - w)\frac{I_{\mathrm{asy}}}{c_{\mathrm{asy}}}\left(\frac{c_{\mathrm{asy}}}{\mathcal{R}_0 I_{\mathrm{asy}}} - \frac{m}{\mathcal{R}_0 I_{\mathrm{asy}}}\mathcal{K}(\zeta) - \frac{\sigma_{\mathrm{asy}}^2}{4}\right) + \frac{m + w I_{\mathrm{asy}}}{m + \mathcal{R}_0 I_{\mathrm{asy}}} - \frac{1}{\mathcal{R}_0}$$
yields two local typographical discrepancies in line 770:

1. **Prefactor sign**: Because
   $$\frac{1 - w}{\mathcal{R}_0} - \frac{1}{\mathcal{R}_0} + \frac{m + w I_{\mathrm{asy}}}{m + \mathcal{R}_0 I_{\mathrm{asy}}} = +\frac{m(\mathcal{R}_0 - w)}{\mathcal{R}_0^2 I_{\mathrm{asy}}} + O(m^2), \qquad -\frac{m}{\mathcal{R}_0} = +\frac{m}{\mathcal{R}_0 c_{\mathrm{asy}}}(-c_{\mathrm{asy}}),$$
   and `-(1 - w) * m / (R₀ c_asy) * K(ζ)` matches `+m / (R₀ c_asy) * (-(1 - w) K(ζ))`, the overall prefactor of the parenthesized group is **`+m / (R₀ c_asy)`**, rather than `-m / (R₀ c_asy)`.
2. **`R₀` factor in the fourth parenthesized term**: From `+m * I_asy * σ_asy² / (4 c_asy) = (m / (R₀ c_asy)) * (R₀ I_asy σ_asy² / 4)`, the fourth term inside the parentheses is **`+R₀ I_asy σ_asy² / 4`**, rather than `+I_asy σ_asy² / (4 R₀)`.

With these two corrections, the exact algebraic identity (including the explicit `O(m²)` remainder) is:
$$\text{composite residual} = +\frac{m}{\mathcal{R}_0 c_{\mathrm{asy}}} \left( \frac{c_{\mathrm{asy}}}{\mathcal{R}_0 I_{\mathrm{asy}}}(\mathcal{R}_0 - w) - (1 - w)\mathcal{K}(\zeta) - c_{\mathrm{asy}} + \frac{\mathcal{R}_0 I_{\mathrm{asy}} \sigma_{\mathrm{asy}}^2}{4} \right) - (1 - w)\frac{I_{\mathrm{asy}}\sigma_{\mathrm{asy}}^2}{4 c_{\mathrm{asy}}} + \frac{m^2}{\mathcal{R}_0 c_{\mathrm{asy}}}\mathcal{K}(\zeta) - \frac{m^2(\mathcal{R}_0 - w)}{\mathcal{R}_0^2 I_{\mathrm{asy}}(m + \mathcal{R}_0 I_{\mathrm{asy}})}.$$

Because `c_asy, I_asy, σ_asy² = O(ε)` and `ε² ≪ m ≪ ε` imply `(1 - w) I_asy σ_asy² / (4 c_asy) = O(ε) ≪ m / (R₀ c_asy)` (and the `O(m² / ε)` and `O(m² / ε²)` remainder terms as well as `-c_asy + R₀ I_asy σ_asy² / 4 = O(ε)` are subleading relative to `m / (R₀ c_asy)`), setting the leading `O(m / (R₀ c_asy))` coefficient to zero yields the exact downstream equation `ζ K(ζ) - (R₀ - w) / (1 - w) = 0` (Eq. (27b), line 774) regardless of the overall sign of `m / (R₀ c_asy)`.

### Lean Verification

- Exact amended identity: `Papers.arxiv_2609_30515.erratum_L770_exact_expansion` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)
- Downstream equivalence of Eq. (27b): `Papers.arxiv_2609_30515.erratum_L770_downstream_sound` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)
- Concrete counterexample on `expKernel` showing `printedL770Expr` differs strictly from both `repairedL770Expr` and `smallMCompositeOuterResidual`: `Papers.arxiv_2609_30515.erratum_L770_counterexample` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)

---

### 2. Omitted `I_asy` Factor in Small-`m` Derivative Integral (`arxiv-submission-01.tex:788`)

### Source Claim

In Appendix B (`arxiv-submission-01.tex:788`), the leading-order asymptotic of the closure derivative integral is printed as:

$$\int_0^\infty K'(u) r_{\mathrm{asy}}(-u)\,du \sim \frac{1 - w}{c_{\mathrm{asy}}} \mathcal{H}\!\left(\frac{\mathcal{R}_0 I_{\mathrm{asy}}}{c_{\mathrm{asy}}}\right) + O(\sigma_{\mathrm{asy}}, m).$$

### Discrepancy and Adjusted formulation

From the composite approximation Eq. (35) (`arxiv-submission-01.tex:757`), the prefactor multiplying `(1 - m - w) / c_asy` is **`I_asy`** (so `I_asy / c_asy = ζ_star / R₀ = O(1)`). Consequently, the factor `I_asy` was omitted on the right-hand side of line 788; the true leading-order asymptotic is:

$$\int_0^\infty K'(u) r_{\mathrm{asy}}(-u)\,du \sim \frac{1 - w}{c_{\mathrm{asy}}} I_{\mathrm{asy}} \mathcal{H}\!\left(\frac{\mathcal{R}_0 I_{\mathrm{asy}}}{c_{\mathrm{asy}}}\right) + O(\sigma_{\mathrm{asy}}, m).$$

Since `I_asy = O(ε)` and `c_asy = O(ε)`, the repaired right-hand side remains finite and positive as `ε → 0⁺`, whereas the literally printed right-hand side `(1 - w) / c_asy * H(R₀ I_asy / c_asy)` diverges to `+∞`. Moreover, line 792 directly below (`(1 - w) σ_asy² (R₀ I_asy / c_asy) H(R₀ I_asy / c_asy) - c_asy = 0`) already uses the repaired expression with `I_asy` present, so all downstream results (Eq. (27a)) are unaffected.

### Lean Verification

- Exact outer integral matching `repairedL788Expr`: `Papers.arxiv_2609_30515.erratum_L788_outer_integral_eq` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)
- Line 792 consistency comparison: `Papers.arxiv_2609_30515.erratum_L788_downstream_consistency` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)
- Concrete `expKernel` counterexample (`printedL788Expr` exceeds `repairedL788Expr` by a factor of 20): `Papers.arxiv_2609_30515.erratum_L788_expKernel_counterexample` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)
- Asymptotic divergence (`printedL788Expr → +∞` while `repairedL788Expr` and the composite integral `∫ K'(u) smallMRComp(-u) du` converge to `(1 - w) ζ_star / R₀ * H(ζ_star)`): `Papers.arxiv_2609_30515.erratum_L788_asymptotic_divergence` and `Papers.arxiv_2609_30515.erratum_L788_composite_integral_tendsto` (`Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean`)

---

### 3. Minor Subscript Typographical Note (`arxiv-submission-01.tex:388`)

In Remark 2 (`arxiv-submission-01.tex:388`), the displayed formula for `r_asy(0)` omits the `asy` subscript in the argument `U(m² σ² / (2 c_asy²))`, whereas lines 391 and 395 consistently write `σ_asy²`. The formalization (`AsymptoticPulse.recoveredAsy_zero_eq_erfcU`) uses `σ_asy²`.

---

### 4. Tacit Derivative Bound `K'(z) ≤ 1` for `g₁'(0) ≤ R₀ R_e` (`arxiv-submission-01.tex:305–307`)

### Source Claim

In §2 (`arxiv-submission-01.tex:303–307`), conditions `i.)–iii.)` on the normalized cross-immunity kernel together with `K'(0) = 1` are invoked to conclude:

$$0 < g_1'(0) \leq \mathcal{R}_0 R_e.$$

### Discrepancy and Adjusted formulation

Conditions `i.)–iii.)` (`K(z) = 0` for `z ≤ 0`, `0 < K(z) ≤ 1` monotone increasing for `z > 0`, `lim_{z→0⁺} K(z)/z = 1`) together with `lim_{z→∞} K(z) = 1` do not prevent `K'(z) > 1` on `(0, ∞)`. For instance,
$$K_1(z) = \begin{cases} 1 - \dfrac{1}{1 + z + 100 z^3}, & z > 0, \\ 0, & z \leq 0, \end{cases}$$
satisfies `IsNormalizedKernel K₁` and `lim_{z→∞} K₁(z) = 1`, yet `K₁'(1/10) = 25/9 > 1`. Choosing the smooth (`C^∞`) strictly positive integrable recovered density `r_e(v) = (1/1000) exp(-v²) + 200 exp(-10⁶ (v + 1/10)²)` (`R_e = ∫ r_e = (201/1000) √π < 1/2`, compatible with `S_e + I_e + R_e = 1` for `S_e, I_e > 0`) yields `g₁'(0) ≥ 0.375 R₀ > 0.37 R₀ > R₀ R_e`. Adding the sharp hypothesis `∀ z > 0, K'(z) ≤ 1` restores `0 < g₁'(0) ≤ R₀ R_e` (`ModelReduction.pulseG1_deriv_zero_bounds`).

### Lean Verification

- Kernel construction and `K₁'(1/10) > 1`: `Papers.arxiv_2609_30515.counterexampleK1`, `Papers.arxiv_2609_30515.isNormalizedKernel_counterexampleK1` (`Papers/arxiv_2609_30515/KernelErrata.lean`)
- Regularity, decay, and mass `< 1/2` of `counterexampleR1`: `Papers.arxiv_2609_30515.erratum_L305_counterexampleR1_regularity` (`Papers/arxiv_2609_30515/KernelErrata.lean`)
- Explicit `g₁'(0) > R₀ R_e` counterexample: `Papers.arxiv_2609_30515.erratum_L305_pulseG1_deriv_counterexample` (`Papers/arxiv_2609_30515/KernelErrata.lean`)
- Repaired upper bound with `hK'_le_one`: `Papers.arxiv_2609_30515.pulseG1_deriv_zero_bounds` (`Papers/arxiv_2609_30515/ModelReduction.lean`)

---

### 5. Tacit Far-Field Limit `lim_{z→∞} K(z) = 1` (`arxiv-submission-01.tex:150, 282, 299, 775, 780`)

### Source Claim

In §1.1 (`arxiv-submission-01.tex:149–156`), condition `ii.)` states only that `K(z)` is monotone increasing and `0 < K(z) ≤ 1` for `z > 0`, without explicitly stating `lim_{z→∞} K(z) = 1`. Downstream statements deduce `lim_{u→+∞} g₁(u) = R₀(1 - I_e) - 1` (`arxiv-submission-01.tex:282, 299`) and `lim_{ζ→0⁺} ζ K(ζ) = 1` (`arxiv-submission-01.tex:775, 780`), yielding a unique root `ζ_star > 0` to `ζ K(ζ) = (R₀ - w)/(1 - w)` for all `R₀ > 1 > w`.

### Discrepancy and Adjusted formulation

Conditions `i.)–iii.)` alone admit
$$K_2(z) = \begin{cases} \dfrac{1 - e^{-2z}}{2}, & z > 0, \\ 0, & z \leq 0, \end{cases}$$
which satisfies `IsNormalizedKernel K₂` (`K₂'(0⁺) = 1`) yet converges to `1/2` as `z → +∞`. Under `K₂`:
1. With `R₀ = 2`, `S_e = 1/3`, `I_e = 1/3`, and `r_e(v) = (1/6) exp(-|v|)` (`S_e + I_e + R_e = 1`), one has `g₁(u) ≤ 0` for all `u`, contradicting `lim_{u→+∞} g₁(u) = 2(1 - 1/3) - 1 = 1/3`.
2. Since `K₂(z) ≤ 1/2` everywhere, `ζ K₂(ζ) ≥ 2` for every `ζ > 0`, contradicting `lim_{ζ→0⁺} ζ K₂(ζ) = 1` and leaving no positive root to `ζ K₂(ζ) = (R₀ - w)/(1 - w)` for `(R₀, w) = (3/2, 0)`.

Adding the explicit far-field normalization `Tendsto K atTop (𝓝 1)` repairs both conclusions (`ModelReduction.tendsto_pulseG1_atTop`, `ModelReduction.tendsto_pulseG1_atTop_of_mass_eq`, `SmallMRegime.tendsto_mul_smallMFuncK_nhdsGT_zero`, `SmallMRegime.existsUnique_smallMNonlinearEq`, `SmallMRegime.existsUnique_smallMLeadingSystem`). Note that `SmallMPeakAndErrata.erratum_L788_composite_integral_tendsto` does not require `K(∞) = 1`, since any bounded monotone normalized kernel has integrable derivative `K'` on `(0, ∞)`.

### Lean Verification

- Kernel construction and `K₂ → 1/2`: `Papers.arxiv_2609_30515.counterexampleK2`, `Papers.arxiv_2609_30515.isNormalizedKernel_counterexampleK2` (`Papers/arxiv_2609_30515/KernelErrata.lean`)
- Forward-limit counterexample (`L282, 299`): `Papers.arxiv_2609_30515.erratum_L282_pulseG1_atTop_counterexample` (`Papers/arxiv_2609_30515/KernelErrata.lean`)
- Small-`m` limit and rootless counterexample (`L775, 780`): `Papers.arxiv_2609_30515.erratum_L775_smallM_nonlinear_counterexample` (`Papers/arxiv_2609_30515/KernelErrata.lean`)

---

### 6. Lambert-W Crossover Upper-Threshold Typographical Note (`arxiv-submission-01.tex:816, 819`)

In Appendix B (`arxiv-submission-01.tex:816, 819`), the upper validity threshold of the Lambert-W peak-separation branch is printed as `ε² ≪ m ≪ ε² √|log ε|`. Because `c_asy = O(ε)`, `σ_asy = O(√ε)`, and `z ~ √(2 log(1 / σ_asy)) ~ √|log ε|` (`L814`), the dominance condition `m / c_asy ≪ σ_asy z` (`L808`) actually yields `m ≪ c_asy σ_asy z = O(ε^{3/2} √|log ε|)`, matching the adjacent logarithmic regime `ε^{3/2} √|log ε| ≪ m ≪ ε` (`L808, 820`). This scaling (`c σ z / (ε^{3/2} √|log ε|) → C₀ √S₀ > 0` while `(ε² √|log ε|) / (c σ z) → 0`) is proved in `SmallMPeakAndErrata.lambertW_crossover_threshold_verified`, and the `O(√(ε |log ε|))` peak-separation scaling (`L823`) holds rigorously for both branches (`SmallMPeakAndErrata.isBigO_smallMPeakSepLambertW_leading` and `SmallMPeakAndErrata.isBigO_smallMPeakSepLog_leading`).

## Source & Attribution

- **Title**: *Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary SIR model*
- **Author(s)**: Daniel Gomez, Joshua B. Plotkin
- **Copyright**: Copyright © 2026 Daniel Gomez, Joshua B. Plotkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.30515 (`arXiv:2609.30515v1`); arXiv q-bio.PE (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, theorems, asymptotics, exact integral identities, exponential-kernel reductions, large-`m` optimal-virulence results, and discrepancy verifications are proved inside `namespace Papers.arxiv_2609_30515` strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Sections 3.1–3.2 of `arxiv-submission-01.tex` (numerical continuation of the nonlinear closure system via `SciPy` `brentq`/`fsolve` and `SBDF-2 IMEX` PDE simulations plotted in Figures 2–5) are empirical computational studies rather than analytical theorems; their underlying analytical equations, monotonicity properties, and leading-order regime asymptotics are formalized in full. Minor kernel-hypothesis clarifications (`arxiv-submission-01.tex:150, 282, 299, 305, 775, 780`) and display discrepancies in Remark 2 (`L388`) and Appendix B (`L770, 788, 816, 819`) are verified and repaired with explicit counterexamples in `## Formalization Notes`, leaving all downstream formulas (Eqs. (27a)–(27b)) intact.

## Module Map

- [Defs.lean](Papers/arxiv_2609_30515/Defs.lean) — Cross-immunity kernel predicates (`IsCrossImmunityKernel`, `IsNormalizedKernel`), `expKernel`, dimensional/non-dimensional eco-evolutionary SIR systems, traveling pulse ODEs, WKB Gaussian and recovered profiles, small-`m` functionals `smallMFuncK`/`smallMFuncH`, and large-`m` `totalInfectedLargeM`/`optimalVirulenceLargeM`.
- [ModelReduction.lean](Papers/arxiv_2609_30515/ModelReduction.lean) — Dimensional population balance Eq. (6), Fubini kernel rescaling and non-dimensionalization Eqs. (9a)–(11b), disease-free linearization threshold `R₀ > 1` (plus `isDimSIRSolution_dfe`), traveling-pulse reduction Eqs. (12)–(14b), mass conservation and proportion bounds Eq. (15), strict monotonicity and unique root of `g₁` Eq. (16a) (with `pulseG1_deriv_zero_bounds` and `deriv_pulseG1_zero_bounds`), and marginal stability speed lower bound `c ≥ ε c₀` Eq. (17).
- [ExactIdentities.lean](Papers/arxiv_2609_30515/ExactIdentities.lean) — Population-weighted moments (`pulseAvg`, `pulseCov`, `pulseVar`), exact mean growth balance `⟨g₁⟩ = 0`, Price equation `cov[g₁, u] = c`, Fisher's fundamental theorem counterpart `var[g₁] + ε² ⟨g₁''⟩ = c ⟨g₁'⟩`, moving-frame Fisher balance Eq. (24), and leading-order Gaussian checks.
- [AsymptoticPulse.lean](Papers/arxiv_2609_30515/AsymptoticPulse.lean) — Liouville WKB transformation, quadratic Taylor expansion of the phase integral Eqs. (18a)–(18b), asymptotic recovered ODE Eqs. (19a)–(19c) with integrability and backward-integrating-factor uniqueness, closure equivalence Eqs. (20a)–(20b), Remark 1 asymptotic mass conservation, and Remark 2 `erfc`/`erfcU` representation and rescaled IVP Eqs. (21)–(22c).
- [LargeMRegime.lean](Papers/arxiv_2609_30515/LargeMRegime.lean) — Large-`m` (`m ≫ √ε`) closed-form solution Eq. (25), uniqueness, hyperbola identity `c_asy σ_asy² = 8 ε²`, comparative statics in `(m, w, R₀, ε)`, `erfc` tail asymptotic Eq. (32) for `r_asy`, outer Gaussian approximation `recoveredAsyOuter`, and dominated-convergence outer closure integrals (Appendix A).
- [SmallMRegime.lean](Papers/arxiv_2609_30515/SmallMRegime.lean) — Small-`m` (`ε² ≪ m ≪ ε`) functionals `smallMFuncK` and `smallMFuncH` Eq. (26), integration-by-parts identities, exact `erfc` inner integral `-1/4` and dominated-convergence limit, continuity, strict monotonicity, boundary limits, unique solvability of `ζ K(ζ) = (R₀ - w) / (1 - w)` Eq. (27b), and leading-order system Eq. (27a).
- [SmallMPeakAndErrata.lean](Papers/arxiv_2609_30515/SmallMPeakAndErrata.lean) — Matched composite recovered profile `smallMRComp` (Eq. (35)), stationary-point derivative, approximate peak root existence/uniqueness (Eq. (36)), negativity and strict `m`-monotonicity of the peak lag (`L458–459, L823`), logarithmic and `Real.lambertW` peak-separation branches (Eq. (37)) with `O(√(ε |log ε|))` bounds and crossover threshold `lambertW_crossover_threshold_verified`, and Appendix B formalization-note verifications (`L770`, `L788`, `L816`, `L819`).
- [KernelErrata.lean](Papers/arxiv_2609_30515/KernelErrata.lean) — Normalized-kernel counterexamples `counterexampleK1` (`L305–307`, exhibiting the need for `K'(z) ≤ 1`) and `counterexampleK2` (`L150, 282, 299, 775, 780`, exhibiting the need for `lim_{z→∞} K(z) = 1`).
- [ExponentialKernel.lean](Papers/arxiv_2609_30515/ExponentialKernel.lean) — Three simplifications for `expKernel` (§2.5, Eq. (28), and Appendix C): localization PDEs Eq. (29a) and far-field limits Eqs. (29b)–(29c), moments `momentQ`/`momentJ` via `erfcU`, closure system reduction Eqs. (39a)–(39b), three-term linear recursion, convergent series Eq. (38), and `TauCeti.lowerIncompleteGamma` representations of `K(ζ)` and `H(ζ)`.
- [OptimalVirulence.lean](Papers/arxiv_2609_30515/OptimalVirulence.lean) — Large-`m` total infected population maximization (§3.3, Eq. (31) and Figure 7), positivity threshold, quadratic reparameterization, strict global optimum at `optimalVirulenceLargeM`, complete `(R₀, b₀)` phase diagram across `2 ≤ b₀`, `2 m ≤ b₀ < 2`, and `m < b₀ < 2 m`, interval-width monotonicity and blow-up, and joint non-vacuity witnesses.
- [Formalization Notes](#formalization-notes) — Statement discrepancies and local repairs for `arxiv-submission-01.tex:150, 282, 299, 305, 388, 770, 775, 780, 788, 816, 819`.
