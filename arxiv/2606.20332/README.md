# Data-Dependent Shepard Approximation through an Adaptive Modification of the Shape Parameter

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system) of:

> José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and Dionisio F. Yáñez,
> *Data dependent Shepard approximation through and adaptive modification of the shape parameter*,
> `arXiv:2606.20332` (`main_arxiv.tex`).

## Formalization Notes

Source reference: José Kuruc, Juan Ruiz-Álvarez, Bo Wang, and Dionisio F. Yáñez,
*Data dependent Shepard approximation through and adaptive modification of the shape parameter*,
`arXiv:2606.20332` (`main_arxiv.tex`, compiled TeX lines `1–1038`).

Below are seven statement discrepancies observed when formalizing compiled `main_arxiv.tex` (`arXiv:2606.20332`). Each entry gives the source location, a factual explanation, a compiling Lean counterexample on canonical carriers satisfying the paper's standing assumptions, and the amended theorem. Formalization conventions (non-formalization notes) are separated at the end.

---

### 1. Proposition 2.1 — smooth-region limit shift `ε / (1 + c)` vs `ε` (`arXiv:2606.20332`, Section 2, `lines 194–203`)

* **Source statement**: For $\tilde{\varepsilon}_i = \varepsilon / (c + \exp(-(C I_i)^t))$ ((4)–(5)), Proposition 2.1 writes $\tilde{\varepsilon}_i = \varepsilon(1 + \mathcal{O}(h^{mt}))$ in smooth regions where $I_i = \mathcal{O}(h^m)$.
* **Note**: For any fixed constant $c > 0$ (such as $c = 10^{-16}$ in Sections 2 and 5), $\exp(-(C I_i)^t) \to 1$ as $I_i \to 0$, so $\tilde{\varepsilon}_i \to \varepsilon / (1 + c)$ rather than $\varepsilon$. Consequently $\tilde{\varepsilon}_i - \varepsilon = \mathcal{O}(h^{mt})$ fails whenever $c > 0$ and $\varepsilon \ne 0$ (consistent with Section 3 item `(B2)`, `lines 321, 324`, and Remark 3, `line 488`, which use $\varepsilon_{\min} = \varepsilon / (1 + c)$, as well as Remark 1, `line 475`, which relies on $c > 0$).
* **Counterexample**: `AdaptiveShepard.not_adaptiveShape_sub_self_isBigO` ([`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean)) proves $\neg\big((\lambda h.\,\tilde{\varepsilon}(h^m) - \varepsilon) = \mathcal{O}_{h \to 0^+}(h^{mt})\big)$ for all $\varepsilon \ne 0$, $c > 0$, $C > 0$, $t \ge 1$, $m > 0$.
* **Formalized statement**: `AdaptiveShepard.adaptiveShape_sub_smooth_limit_le` and `AdaptiveShepard.adaptiveShape_sub_smooth_limit_isBigO` ([`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean)) prove $\tilde{\varepsilon}_i - \varepsilon / (1 + c) = \mathcal{O}_{h \to 0^+}(h^{mt})$.

### 2. Appendix A.1 — Gaussian inequality on $0 < x < 1$ (`arXiv:2606.20332`, `lines 866–885`)

* **Source statement**: Claims $e^{-x^2} \le e^{-x}$ for all $x > 0$ (stating that $-x^2 > -x$ on $0 < x < 1$), yielding (A.1) with $C_1 = 1$, $C_2 = 1$, $p = 1$.
* **Note**: On $0 < x < 1$, one has $x^2 < x$ and hence $-x^2 > -x$, which reverses the inequality to $e^{-x^2} > e^{-x}$ (e.g., at $x = 1/2$, $e^{-1/4} > e^{-1/2}$).
* **Counterexample**: `AdaptiveShepard.not_expDecayBound_gaussianRBF_one` ([`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean)) proves `¬ ExpDecayBound gaussianRBF 1 1 1`.
* **Amended theorems**: Either `p = 2` holds directly with `C₁ = 1, C₂ = 1` (`AdaptiveShepard.expDecayBound_gaussianRBF_p2`), or completing the square $x - x^2 \le 1/4$ repairs `p = 1, C₂ = 1` to `C₁ = exp(1/4)` (`AdaptiveShepard.expDecayBound_gaussianRBF_repaired`).

### 3. Appendix A.2 — Inverse multiquadric (IMQ) exponential decay (`arXiv:2606.20332`, `lines 887–907`)

* **Source statement**: Compiled Appendix A.2 asserts $1 + x \ge e^{x/2}$ for all $x > 0$ and deduces (A.1) for $\phi(r) = (1 + r^2)^{-1/2}$ with $C_1 = 1$, $C_2 = 1/4$, $p = 1$. (Note that the corresponding IMQ row in Table 1, line 143, is commented out in the TeX source, whereas Appendix A.2 is compiled.)
* **Note**: $1 + x \ge e^{x/2}$ fails for large $x$, and because $(1 + r^2)^{-1/2}$ decays algebraically like $r^{-1}$ as $r \to \infty$, `imqRBF` satisfies no bound of the form $C_1 \exp(-C_2 r^p)$ for any $C_1 > 0$, $C_2 > 0$, $p \ge 1$.
* **Counterexample / impossibility**: `AdaptiveShepard.not_expDecayBound_imqRBF` ([`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean)) proves `∀ C₁ C₂ p, ¬ ExpDecayBound imqRBF C₁ C₂ p`. (Positivity, continuity, antitonicity, and discrete-delta convergence `tendsto_imqRBF_delta_atTop` remain valid and are formalized.)

### 4. Appendix A.3 — Matérn $\mathcal{C}^2$ prefactor (`arXiv:2606.20332`, `lines 912–924`)

* **Source statement**: Uses $1 + x \le e^x$ to assert $e^{-x}(1 + x) \le e^{-x} e^{x/2} = e^{-x/2}$ for all $x > 0$, giving (A.1) with $C_1 = 1$, $C_2 = 1/2$, $p = 1$.
* **Note**: $1 + x \le e^{x/2}$ fails on $(0, x_0)$ where $x_0 \approx 2.51286$; at $x = 1$, $2 e^{-1} > e^{-1/2}$ since $e < 4$.
* **Counterexample**: `AdaptiveShepard.not_expDecayBound_maternC2RBF_one` ([`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean)) proves `¬ ExpDecayBound maternC2RBF 1 (1 / 2) 1`.
* **Formalized statement**: `AdaptiveShepard.expDecayBound_maternC2RBF_repaired` proves the sharp bound `ExpDecayBound maternC2RBF (2 * Real.exp (-(1 / 2 : ℝ))) (1 / 2) 1`, using $(1 + x) e^{-x/2} \le 2 e^{-1/2}$ for all $x \in \mathbb{R}$.

### 5. Section 3 — Near-only jump definition (11) (`arXiv:2606.20332`, `lines 346–350, 408–409`)

* **Source statement**: Defines $\|f\|_d := \max\{|f^+(\mathbf{x}_i) - f^-(\mathbf{x}_j)| : i \in I^+_{\mathrm{near}},\, j \in I^-_{\mathrm{near}}\}$ ((11)) and asserts in the proof of Theorem 3.1 (`line 409`) that $|\bar f^-(\mathbf{x}) - f^+(\mathbf{x})| \le \|f\|_d$ throughout the near belt.
* **Note**: Two distinct obstructions prevent the near-pair maximum $\|f\|_d$ from bounding $|\bar f^-(\mathbf{x}) - f^+(\mathbf{x})|$: (i) far wrong-side nodes in $I^-_{\mathrm{far}}$ contribute to $\bar f^-(\mathbf{x})$ even when every pair in $I^+_{\mathrm{near}} \times I^-_{\mathrm{near}}$ has zero jump; (ii) even when $I^+_{\mathrm{far}} = I^-_{\mathrm{far}} = \emptyset$, a nonconstant smooth $f^+$ can differ more from $f^-(\mathbf{x}_j)$ at the evaluation point $\mathbf{x}$ than at the sample nodes $\mathbf{x}_i \in I^+_{\mathrm{near}}$.
* **Counterexamples**: `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_farNodes` and `AdaptiveShepard.not_sideWeightedAvg_sub_le_salto_of_varying_fPlus` ([`Section3Counterexamples.lean`](Papers/arxiv_2606_20332/Section3Counterexamples.lean)) exhibit smooth $f^+, f^-$ and Gaussian weights where the near-pair supremum is strictly smaller than $|\bar f^-(x) - f^+(x)|$.
* **Formalized statement**: [`SmearingBeltAnalysis.lean`](Papers/arxiv_2606_20332/SmearingBeltAnalysis.lean) assumes an explicit uniform wrong-side jump bound `∀ i ∈ Iminus, |y i - fPlusVal| ≤ M_jump` (`error_abs_le_of_side_bounds`, `error_le_of_smearingThreshold_le`, `adaptiveShepard_error_le_of_continuous_sep`).

### 6. Theorem 3.1 — omitted `δ_smooth` shift and negative logarithm clamping (`arXiv:2606.20332`, `lines 364–379, 437–441`)

* **Source statement**: Under (12) ($\delta > \delta_{\mathrm{far}} + \delta_{\mathrm{smooth}}$), defines $d_\star^{\mathrm{const}}(\mathbf{x})$ and $d_\star^{\mathrm{adap}}(\mathbf{x})$ using $\delta \phi_{\mathrm{den}}(\mathbf{x}) - \|f\|_d B_{\mathrm{far}}$ in the denominator inside $\log$, dropping $\phi_{\mathrm{den}}(\mathbf{x})\delta_{\mathrm{smooth}}(\mathbf{x})$ at `line 439` as a positive term.
* **Note**:
  1. Dropping $\phi_{\mathrm{den}}(\mathbf{x})\delta_{\mathrm{smooth}}(\mathbf{x})$ *enlarges* the upper bound on $W^-_{\mathrm{near}}$ rather than tightening it, making the resulting unshifted threshold smaller and insufficient for $|E(\mathbf{x})| \le \delta$.
  2. Even with $\delta - \delta_{\mathrm{smooth}}$ restored so that $(\delta - \delta_{\mathrm{smooth}})\phi_{\mathrm{den}} - M_{\mathrm{jump}} B_{\mathrm{far}} > 0$, whenever $A M_{\mathrm{jump}} < (\delta - \delta_{\mathrm{smooth}})\phi_{\mathrm{den}} - M_{\mathrm{jump}} B_{\mathrm{far}}$ the logarithm is strictly negative, so raising it to the power $1/p$ requires clamping at $0$.
* **Counterexamples**: `AdaptiveShepard.not_error_le_of_unshifted_smearingThreshold` and `AdaptiveShepard.not_smearingThresholdRaw_radicand_nonneg` ([`Section3Counterexamples.lean`](Papers/arxiv_2606_20332/Section3Counterexamples.lean)).
* **Formalized statement**: `AdaptiveShepard.smearingThreshold` uses $(\delta - \delta_{\mathrm{smooth}})\phi_{\mathrm{den}} - M_{\mathrm{jump}} B_{\mathrm{far}}$ and `max 0` clamping (`smearingThreshold_nonneg`), giving the valid error guarantee `AdaptiveShepard.error_le_of_smearingThreshold_le` ([`SmearingBeltAnalysis.lean`](Papers/arxiv_2606_20332/SmearingBeltAnalysis.lean)).

### 7. Theorem 3.1 — global belt-width ratio vs pointwise threshold ratio (`arXiv:2606.20332`, `lines 383–396`)

* **Source statement**: Claims $\mathrm{width}(B_\delta^{\mathrm{adap}}) / \mathrm{width}(B_\delta^{\mathrm{const}}) \le (1/\kappa)\big(\log_{\mathrm{adap}}(\mathbf{x}) / \log_{\mathrm{const}}(\mathbf{x})\big)^{1/p}$.
* **Note**: The containment $B_\delta^{\mathrm{method}} \subseteq \{d(\mathbf{x}) < \sup d_\star^{\mathrm{method}}\}$ gives upper bounds on each belt width individually, not a lower bound on $\mathrm{width}(B_\delta^{\mathrm{const}})$ matching $d_\star^{\mathrm{const}}(\mathbf{x})$. In concrete configurations with genuine adaptive weights satisfying `(A1)`–`(A3)` and the floor assumption, the pointwise threshold-ratio expression can evaluate uniformly to $1/\kappa = 1/10$ while the actual belt-width ratio exceeds $16/99 > 1/10$.
* **Counterexample**: `AdaptiveShepard.not_smearingBelt_width_ratio_le` ([`Section3Counterexamples.lean`](Papers/arxiv_2606_20332/Section3Counterexamples.lean)).
* **Amended theorems**: `AdaptiveShepard.smearingThresholdRaw_adap_div_const_eq` and `AdaptiveShepard.smearingThreshold_adap_div_const_eq` prove the exact pointwise threshold-ratio identity $d_\star^{\mathrm{adap}}(\mathbf{x}) / d_\star^{\mathrm{const}}(\mathbf{x})$, and `AdaptiveShepard.tendsto_smearingThreshold_ratio_nhdsWithin_zero` confirms its $1/\kappa$ limit as $h_{X^+} \to 0^+$ ([`SmearingBeltAnalysis.lean`](Papers/arxiv_2606_20332/SmearingBeltAnalysis.lean)).

---

### Formalization Conventions

* **Table 1 kernel values at $0$**: `maternC4RBF 0 = 3` and `wendlandC4RBF 0 = 3` directly match the formulas printed in Table 1 (`lines 146, 149`). Discrete-delta convergence as $\varepsilon \to \infty$ holds after normalizing by $\phi(0)$ (`tendsto_kernel_div_zero_delta_atTop` in [`BenchmarksAndIntegration.lean`](Papers/arxiv_2606_20332/BenchmarksAndIntegration.lean)).
* **Standard nondegeneracy guards**: Section 1–4 ratios and thresholds include explicit nonzero/nonempty guards (nonempty $I^+$, positive weight sums, distinct nodes for nodal interpolation limits, and positive grid spacing $h \ne 0$ in Section 4 uniform recovery) matching standard mathematical usage.

## Source & Attribution

- **Title**: *Data dependent Shepard approximation through and adaptive modification of the shape parameter*
- **Author(s)**: José Kuruc, Juan Ruiz-Álvarez, Bo Wang, Dionisio-Félix Yáñez
- **Copyright**: Copyright © 2026 José Kuruc, Juan Ruiz-Álvarez, Bo Wang, Dionisio-Félix Yáñez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.20332 (`arXiv:2606.20332v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Status and Scope

* **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only; zero `sorry`s and zero additional axioms.
* **Compiled source scope**: Covers all formalizable analytical definitions, propositions, theorems, smoothness indicators, smearing-belt error estimates, Appendix A kernel bounds, Section 5 benchmark definitions/regularity, end-to-end stencil-to-belt integration, and joint intended-domain witnesses in the compiled TeX source (`lines 1–1038`).
* **Numerical experiments boundary**: Section 5 MATLAB Halton sequences and plotted error figures (`exp1_sm`–`exp5_2D`) are numerical computations outside the scope of symbolic formal proof. The Section 5 benchmark test functions (`smoothSin1D`, `jumpSin1D`, `franke2D`, `frankeJump2D`), baseline shape-parameter formulas ((17), `sec5AdaptiveShape`), pointwise error definition ((16)), and concrete 1D/2D joint witnesses (`joint_witness_1D_jumpSin1D`, `joint_witness_1D_stencil_indicators`, `joint_witness_2D_frankeJump2D`) are formalized.
* **Table 1 vs Appendix A.2**: Table 1 includes the five compiled kernels (`G`, `M2`, `M4`, `W2`, `W4`); `%`-commented rows (`IMQ`, `M0`, `W0`) in `main_arxiv.tex` are omitted from Table 1, while `imqRBF` from compiled Appendix A.2 is formalized together with a proof (`not_expDecayBound_imqRBF`) that it admits no exponential decay bound.
* **Statement discrepancies**: Seven compiled-source discrepancies are documented with compiling counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section | Lean module | Summary & key declarations |
|:--- |:--- |:--- |
| Sections 1–2, Table 1, Appendix A | [`KernelsAndAdaptiveWeights.lean`](Papers/arxiv_2606_20332/KernelsAndAdaptiveWeights.lean) | Positive-part cutoff `posPart`, radial kernels (`gaussianRBF`, `maternC2RBF`, `maternC4RBF`, `wendlandC2RBF`, `wendlandC4RBF`, `imqRBF`), `shepardInterp` / `classicalShepardInterp` / `adaptiveShepardInterp`, `adaptiveShape`, `harmonicMean`, Proposition 2.1 (`adaptiveShape_sub_smooth_limit_isBigO`, `not_adaptiveShape_sub_self_isBigO`, `mul_le_adaptiveShape_of_log_le`), and Appendix A `ExpDecayBound` theorems & counterexamples. |
| Section 4, Section 2 (P1–P2) | [`SmoothnessIndicators.lean`](Papers/arxiv_2606_20332/SmoothnessIndicators.lean) | Uniform 1D second-difference indicator `indicatorGrid1D` ((13)) and 2D 5-point Laplacian `indicatorGrid2D` ((14)), $C^2$ $O(h^4)$ P1 bounds and P2 jump-sensitivity lower bounds, 1D ($M=3$) and 2D ($M=6$) $P_2$ bases & Vandermonde systems, normal-equation minimum-norm theorem (`sum_sq_le_of_normal`), Tikhonov convergence to `V.pinv` (`tendsto_tikhonovWeights_nhdsWithin_zero`), `scatteredIndicator`, and uniform-grid recovery (`scatteredIndicator_uniformStencil1D`, `scatteredIndicator_uniformStencil2D`). |
| Section 3 (Theorem 3.1, Remarks 1–3) | [`SmearingBeltAnalysis.lean`](Papers/arxiv_2606_20332/SmearingBeltAnalysis.lean) | `localPlusDist`, `interfaceDist`, `nearWrongNodes` / `farWrongNodes`, continuous-separator segment crossing, exact `error_split_identity`, elementary bounds `bound_B1_near` / `bound_B2_far` / `bound_B3_plus_den`, `farErrorFloor`, repaired `smearingThreshold` & `error_le_of_smearingThreshold_le`, `adaptiveShepard_error_le_of_continuous_sep`, belt width containment `smearingBelt_width_le`, exact threshold-ratio identities and `1 / κ` refinement limit (`tendsto_smearingThreshold_ratio_nhdsWithin_zero`), stencil coherence (`mem_nearWrongNodes_of_stencil_crosses`), and compact-support zero-far-floor bounds (`error_le_of_compact_support_zero_far_of_interfaceDist_le`). |
| Section 3 ((11), Theorem 3.1) | [`Section3Counterexamples.lean`](Papers/arxiv_2606_20332/Section3Counterexamples.lean) | Concrete counterexamples on `ℝ` with `gaussianRBF` and `adaptiveShape`: `not_sideWeightedAvg_sub_le_salto_of_farNodes`, `not_sideWeightedAvg_sub_le_salto_of_varying_fPlus`, `not_error_le_of_unshifted_smearingThreshold`, `not_smearingThresholdRaw_radicand_nonneg`, and `not_smearingBelt_width_ratio_le`. |
| Sections 1–2 ($\varepsilon \to \infty$), Section 5, Pipeline | [`BenchmarksAndIntegration.lean`](Papers/arxiv_2606_20332/BenchmarksAndIntegration.lean) | Normalized discrete-delta kernel limits (`tendsto_kernel_div_zero_delta_atTop`), smooth-region stabilization (`tendsto_kernel_adaptiveShape_smooth`), nodal concentration (`tendsto_classicalShepardInterp_node_of_tendsto_zero`, `tendsto_adaptiveShepardInterp_node_of_antitone`), Section 5 test functions (`smoothSin1D`, `jumpSin1D`, `franke2D`, `frankeJump2D`), baseline shape rules ((17)), and end-to-end theorem `adaptiveShepard_error_le_of_stencil_indicators`. |
| Sections 3–5 Joint Non-Vacuity (1D) | [`JointWitnesses.lean`](Papers/arxiv_2606_20332/JointWitnesses.lean) | Non-degenerate 1D joint witnesses on `jumpSin1D`: `joint_witness_1D_jumpSin1D` (with `gaussianRBF` and `indicatorGrid1D`) and `joint_witness_1D_stencil_indicators` (directly instantiating `adaptiveShepard_error_le_of_stencil_indicators`). |
| Sections 3–5 Joint Non-Vacuity (2D) | [`FrankeWitness2D.lean`](Papers/arxiv_2606_20332/FrankeWitness2D.lean) | Non-degenerate 2D joint witness `joint_witness_2D_frankeJump2D` on `frankeJump2D` in `EuclideanSpace ℝ (Fin 2)` with `wendlandC2RBF` and `indicatorGrid2D`. |
| Umbrella module | [`../arxiv-2606.20332.lean`](Papers/arxiv_2606_20332/) | Re-exports all seven modules under `Papers.arxiv_2606_20332`. |

## Highlights

* **Exact normalization & discrete-delta behavior**: `maternC4RBF 0 = 3` and `wendlandC4RBF 0 = 3` in Table 1; normalizing by `φ 0` gives pointwise convergence `φ (ε r) / φ 0 → if r = 0 then 1 else 0` as `ε → ∞` across all six kernels, together with nodal concentration at distinct interpolation points.
* **Scattered & grid smoothness indicators**: `scatteredIndicator` satisfies P1 ($O(h^4)$ on $C^2$ data in 1D and 2D), P2 (explicit jump-sensitivity lower bounds across arbitrary partitions), and algebraically recovers `indicatorGrid1D` and `indicatorGrid2D` on uniform 3-point and 5-point stencils.
* **Concrete joint intended-domain witnesses**: Both main smearing-belt theorems—general exponential-decay (`adaptiveShepard_error_le_of_stencil_indicators` / `adaptiveShepard_error_le_of_continuous_sep`) and compact-support zero-far-floor (`error_le_of_compact_support_zero_far_of_interfaceDist_le`)—are verified jointly with nonconstant smooth-side values and nonempty near and far wrong-side node sets on `jumpSin1D` and `frankeJump2D`.
