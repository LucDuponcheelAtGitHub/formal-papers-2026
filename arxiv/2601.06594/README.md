# Radial Measures of Pseudo-Cones (`arXiv:2601.06594v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rolf Schneider's *"Radial measures of pseudo-cones"* (`arXiv:2601.06594v1`).

## Source & Attribution

- **Title**: *Radial measures of pseudo-cones*
- **Author(s)**: Rolf Schneider
- **Copyright**: Copyright © 2026 Rolf Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.06594 (`arXiv:2601.06594v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Let $C \subset E$ be a salient closed convex cone with nonempty interior in a nontrivial finite-dimensional Euclidean space $E$ of dimension $n \ge 2$, with polar cone $C^\circ$, spherical domains $\Omega_C = \mathbb{S}^{n-1} \cap \mathrm{int}\,C$ and $\Omega_{C^\circ} = \mathbb{S}^{n-1} \cap \mathrm{int}\,C^\circ$, and class $ps(C)$ of $C$-pseudo-cones. For a $C^1$ strictly decreasing function $G : (0, \infty) \to (0, \infty)$ with $F(x) = -x G'(x)$ bounded above on $[a, \infty)$ for every $a > 0$, Schneider introduces:

1. The **$F$-radial measure** $\mu_{F,K} = (\alpha_K)_\sharp \nu_{F,K}$ on $\mathrm{cl}\,\Omega_{C^\circ}$ (the pushforward under the radial Gauss map $\alpha_K$ of the measure $\nu_{F,K}$ on $\Omega_C$ with density $F \circ \varrho_K$ with respect to spherical Lebesgue measure) and the **radial weight functional** $J_G(K) = \int_{\Omega_C} (G \circ \varrho_K)(v)\,\mathrm{d}v$.
2. **First variation formula (Theorem 1)**: for any $K \in ps(C)$ and continuous $g : \mathrm{cl}\,\Omega_{C^\circ} \to \mathbb{R}$, perturbing $\overline{h}_K$ via $h_t = \overline{h}_K e^{t g}$ and taking the closed-domain Wulff shape $K_t = [h_t]$ yields
   $$\frac{\mathrm{d}}{\mathrm{d}t} J_G(K_t)\Big|_{t=0} = -\int_{\mathrm{cl}\,\Omega_{C^\circ}} g\,\mathrm{d}\mu_{F,K}.$$
3. **Dual Minkowski existence problem for $q < 0$ (Theorem 2)**: specializing to $G(x) = x^q$ and $F(x) = |q| x^q$ ($q < 0$) recovers $\mu_{F,K} = |q| n \widetilde{C}_q(K, \cdot)$ and $J_G(K) = n \widetilde{V}_q(K)$ in terms of the $q$th dual curvature measure and $q$th dual volume. Using uniform origin-distance bounds (Lemma 2) and Blaschke selection for $C$-pseudo-cones, every nonzero finite Borel measure $\varphi$ concentrated on $\mathrm{cl}\,\Omega_{C^\circ}$ is realized as $\widetilde{C}_q(K, \cdot) = \varphi$ for some $K \in ps(C)$.

## Module Map

- [`Papers/arxiv_2601_06594.lean`](Papers/arxiv_2601_06594/): root export module re-exporting all five submodules below.
- [`Basic.lean`](Papers/arxiv_2601_06594/Basic.lean): definitions and basic properties of $\nu_{F,K}$, $\mu_{F,K}$, $J_G(K)$, $\widetilde{V}_q(K)$, $\widetilde{C}_q(K, \cdot)$, identities `(2.1)`, `(4.0)`, `(4.0a)`, positive homogeneity, and boundary concentration on $\mathrm{cl}\,\Omega_{C^\circ} \setminus \Omega_{C^\circ}$ for cone translates $C + z$ ($z \in C \setminus \{o\}$).
- [`Wulff.lean`](Papers/arxiv_2601_06594/Wulff.lean): closed-domain Wulff shapes $[f]$ on $\mathrm{cl}\,\Omega_{C^\circ}$, upper semicontinuity of $\overline{h}_K$, identities `(3.1)`–`(3.3b)`, `(3.2a)` ($[\overline{h}_K] = K$), `(nV2)` ($f \le \overline{h}_{[f]}$), maximizer attainment, smooth-direction outer-normal characterization, and uniform stability of $\varrho_{[f]}$.
- [`Variational.lean`](Papers/arxiv_2601_06594/Variational.lean): extension of Wulff-shape radial bounds and maximizer attainment to upper semicontinuous bounded functions, the logarithmic radial derivative along Wulff perturbations (Lemma 1), the first variation of $J_G$ (Theorem 1), and the first variation of $\widetilde{V}_q$ for $q < 0$.
- [`DualMinkowski.lean`](Papers/arxiv_2601_06594/DualMinkowski.lean): uniform origin-distance bounds $c_1 \le \mathrm{dist}(o, K) \le c_2$ when $\widetilde{V}_q(K) = 1$ (Lemma 2), variational minimization of $\Phi$, and existence for the dual Minkowski problem $\widetilde{C}_q(K, \cdot) = \varphi$ when $q < 0$ (Theorem 2).
- [`ErrataCounterexamples.lean`](Papers/arxiv_2601_06594/ErrataCounterexamples.lean): explicit Euclidean counterexamples in $\mathbb{R}^2$ and $\mathbb{R}^3$ illustrating the three intermediate boundary/singular-direction nuances discussed under [Formalization Notes](#formalization-notes).

## Key Formalized Results

| Source Location (`Radial.measures.tex`) | Lean Declaration (`Papers.arxiv_2601_06594.*`) |
| :--- | :--- |
| Section 2, line 221 ($\mu_{F,C+z}(\Omega_{C^\circ}) = 0$) | `radialMeasure_omegaDualCone_vadd_eq_zero` |
| Section 2, Theorem 1 (lines 229–232) | `hasDerivAt_radialWeightFunctional_wulffPerturb` |
| Section 2 & 4, `(2.1)`, `(4.0)`, `(4.0a)` | `radialMeasure_rpow_eq`, `dualCurvatureMeasurePC_apply`, `radialWeightFunctional_rpow_eq` |
| Section 3, `(3.1)`, `(3.2)`, `(3.2a)`, `(nV2)` | `absPseudoSupportFun_eq_abs_inner_of_isPseudoOuterNormal`, `absPseudoSupportFun_le_abs_inner`, `closedWulffShape_absPseudoSupportFun_eq`, `le_absPseudoSupportFun_closedWulffShape` |
| Section 3, `(3.3)`, `(3.3a)`, `(3.3b)`, lines 290–291 | `le_abs_inner_closedWulffShape`, `div_le_pseudoRadialFun_closedWulffShape`, `exists_isMaxOn_div_inner_closedWulffShape`, `pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn`, `isPseudoOuterNormal_of_div_eq_pseudoRadialFun`, `div_eq_pseudoRadialFun_of_notMem_singularRadialDirs` |
| Section 3, Lemma 1 (lines 295–300) | `tendsto_log_pseudoRadialFun_wulffPerturb` |
| Section 4, lines 377–378 ($\widetilde{C}_q(C+z, \Omega_{C^\circ}) = 0$, change of variables) | `dualCurvatureMeasurePC_omegaDualCone_vadd_eq_zero`, `integral_dualCurvatureMeasurePC`, `integral_dualCurvatureMeasurePC_of_measurable` |
| Section 4, Lemma 2 (lines 389–391) | `exists_pos_bounds_pseudoConeDist_of_dualVolume_eq_one` |
| Section 4, line 441 ($\frac{\mathrm{d}}{\mathrm{d}t}\widetilde{V}_q([h_t])\big|_{t=0}$) | `hasDerivAt_dualVolume_wulffPerturb` |
| Section 4, Theorem 2 (lines 383–385) | `exists_dualCurvatureMeasurePC_eq` |

## Scope & Verification

- Every theorem, lemma, and equation in the compiled source `Radial.measures.tex` (`arXiv:2601.06594v1`) is formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Three intermediate claims in the source prose (concerning boundary continuity/convergence of support functions on $\partial C^\circ$ in dimension $n \ge 3$ and singular boundary directions of Wulff shapes) require minor refinements that do not affect Theorems 1 or 2; see [Formalization Notes](#formalization-notes) for details and machine-checked counterexamples.
- As noted at the end of Section 4 of `arXiv:2601.06594v1` (line 449), uniqueness of the solution $K$ in Theorem 2 is stated as an open problem and is not claimed here.

## Formalization Notes

All main results of `arXiv:2601.06594v1` (`Radial.measures.tex`)—Lemma 1, Theorem 1, Lemma 2, and Theorem 2—hold as stated. Three intermediate prose statements in Sections 3 and 4 require minor boundary or smooth-direction qualifications, each verified by a standard-Lean-axioms counterexample in [`ErrataCounterexamples.lean`](Papers/arxiv_2601_06594/ErrataCounterexamples.lean) together with the sharp repair used in the downstream proofs:

1. **Continuity of $h_K$ on $\partial C^\circ$ in dimension $n \ge 3$ (`Radial.measures.tex:248`, `arXiv:2601.06594v1`)**: The text states that $h_K$ is continuous on all of $C^\circ$ (hence $\overline{h}_K$ is continuous on $\mathrm{cl}\,\Omega_{C^\circ}$). Continuity holds on $\mathrm{int}\,C^\circ$ and in dimension $n = 2$, but in $\mathbb{R}^3$ for the second-order cone $C = \mathrm{iceCreamConeFinThree}$ and $K = \{x \in C \mid x_2 - x_0 \ge 1\}$ (`parabolicSliceIceCream`), $h_K$ jumps along $\partial C^\circ$ (`Papers.arxiv_2601_06594.discontinuousOn_pseudoSupportFun_polarCone`, `pseudoSupportFun_parabolicSliceIceCream_seq`, `pseudoSupportFun_parabolicSliceIceCream_limit`). Upper semicontinuity of $\overline{h}_K$ on $\mathrm{cl}\,\Omega_{C^\circ}$ (`upperSemicontinuousOn_absPseudoSupportFun` in [`Wulff.lean`](Papers/arxiv_2601_06594/Wulff.lean)) holds unconditionally and suffices for Lemma 1 and Theorem 1 (`upperSemicontinuousOn_wulffPerturbFun`, `exists_isMaxOn_div_inner_of_upperSemicontinuousOn`).
2. **Equality $f(u_*) = |\langle \varrho_{[f]}(v)v, u_* \rangle|$ at singular boundary points of $[f]$ (`Radial.measures.tex:274`–`279`, `290`–`291`, `arXiv:2601.06594v1`)**: The text asserts that for continuous nonnegative $f \not\equiv 0$ on $\mathrm{cl}\,\Omega_{C^\circ}$, every outer unit normal $u_*$ of $[f]$ at $\varrho_{[f]}(v)v$ attains the maximum of $u \mapsto f(u)/|\langle v, u \rangle|$ and satisfies $f(u_*) = |\langle \varrho_{[f]}(v)v, u_* \rangle|$. In $\mathbb{R}^2$ on $C = \mathbb{R}_{\ge 0}^2$ (`nonnegQuadrantFinTwo`) with $f(u) = \max(-u_0, -u_1)$ (`maxNegCoordFinTwo`), $[f] = [1, \infty)^2$ (`closedWulffShape_maxNegCoordFinTwo_eq`), and at the singular corner direction $v_0 = (1/\sqrt{2}, 1/\sqrt{2})$ the outer unit normal $u_* = (-1/\sqrt{2}, -1/\sqrt{2})$ violates both claims (`Papers.arxiv_2601_06594.maxNegCoordFinTwo_negDiagUnit_ne_abs_inner`, `Papers.arxiv_2601_06594.not_isMaxOn_maxNegCoordFinTwo_div_inner_negDiagUnit`). Both properties hold for every maximizer (`pseudoRadialFun_closedWulffShape_eq_div_of_isMaxOn`, `isPseudoOuterNormal_of_div_eq_pseudoRadialFun`) and for the unique outer unit normal at every smooth direction $v \in \Omega_C \setminus \eta_{[f]}$ (`div_eq_pseudoRadialFun_of_notMem_singularRadialDirs`), which is all Lemma 1 requires.
3. **Pointwise convergence $\overline{h}_{K_i} \to \overline{h}_{K_0}$ on $\partial\Omega_{C^\circ}$ (`Radial.measures.tex:431`, `arXiv:2601.06594v1`)**: For a convergent sequence $K_i \to K_0$ in $ps(C)$, pointwise convergence holds on $\Omega_{C^\circ}$ but can fail on $\partial\Omega_{C^\circ}$ in dimension $n \ge 3$. On $C = \mathrm{iceCreamConeFinThree}$ with $K_0 = \{x \in C \mid x_2 - x_0 \ge 1\}$ (`tiltedIceCreamLimit`) and $K_i = \{x \in C \mid x_2 - x_0 \ge 1 - x_2/(i + 1)\}$ (`tiltedIceCreamSeq`), we have $K_i \to K_0$ (`tendstoPseudoCone_tiltedIceCreamSeq`) while $\overline{h}_{K_i}(u_0) = 0 \not\to 1/\sqrt{2} = \overline{h}_{K_0}(u_0)$ at $u_0 = (1/\sqrt{2}, 0, -1/\sqrt{2}) \in \partial\Omega_{C^\circ}$ (`Papers.arxiv_2601_06594.not_tendsto_absPseudoSupportFun_tiltedIceCreamSeq`). The upper-limit inequality $\limsup_{i \to \infty} \overline{h}_{K_i}(u) \le \overline{h}_{K_0}(u)$ holds everywhere on $\mathrm{cl}\,\Omega_{C^\circ}$ and, together with Lemma 2 and Fatou's lemma, directly establishes lower semicontinuity of $\Phi$ in Theorem 2 (`exists_minimizer_dualMinkowskiFunctional` in [`DualMinkowski.lean`](Papers/arxiv_2601_06594/DualMinkowski.lean)).
