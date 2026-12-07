# McShane–Whitney Extensions for Fuzzy Lipschitz Maps (`arXiv:2605.00047v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies and minor typographical notes encountered while formalizing `arXiv:2605.00047v1` (*A revised and extended version of McShane-Whitney extensions for fuzzy Lipschitz maps*, *Fuzzy Sets and Systems* 529 (2026) 109731, DOI `10.1016/j.fss.2025.109731`).

### 1. Theorem 5 (lines 175–183): Missing Chain-Domination / Subadditivity Hypothesis

- **Source statement (`arXiv:2605.00047v1`, `main_tex` lines 175–183)**:
  Let $(X, M, \ast)$ be a fuzzy metric space, $(\mathbb{R}, N_{\phi, g}, \circledast)$ a left-continuous Euclidean fuzzy metric space, $S \subseteq X$, and $f : (S, M, \ast) \times (0, +\infty) \to (\mathbb{R}, N_{\phi, g}, \circledast)$ a fuzzy Lipschitz map with dilation $K(t) > 0$. Assuming $\frac{K(t)}{g(t)}(1 - M(x, y, t)) < \phi(+\infty)$ for all $x, y \in X$ and $t > 0$, Theorem 5 concludes that $f$ extends as a fuzzy Lipschitz map to $X \times (0, +\infty)$.
- **Discrepancy in the proof (`main_tex` lines 199–212)**:
  For each $t > 0$, the proof defines the chain infimum
  $$d_t(x, y) = \inf_{n \in \mathbb{N}} \left\{ \sum_{i=1}^n \phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(x_i, x_{i+1}, t))\right) \;\middle|\; x_1 = x,\; x_{n+1} = y,\; x_i \in X \right\}$$
  and asserts that the single-step bound $|f(x, t) - f(y, t)| \le \phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(x, y, t))\right)$ for $x, y \in S$ automatically yields $|f(x, t) - f(y, t)| \le d_t(x, y)$ for all $x, y \in S$. However, when $\phi^*$ fails subadditivity (e.g., strictly superadditive such as $\phi^*(y) = 4 y^2$ on $[0, 1/2)$) and chains are allowed to pass through intermediate points $x_i \in X \setminus S$, $d_t(x, y)$ can be strictly smaller than $\phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(x, y, t))\right)$ for $x, y \in S$, so $|f(x, t) - f(y, t)| \le d_t(x, y)$ can fail on $S$ and no fuzzy Lipschitz extension with dilation $K(t)$ exists.
- **Formalized counterexample (`Theorem1Counterexample.lean`)**:
  `Papers.arxiv_2605_00047.counterexample_theorem_1` constructs:
  - $X = [0, 1]$ with stationary Łukasiewicz fuzzy metric $M(x, y, t) = 1 - |x - y| / 2$ ($t > 0$);
  - $(\mathbb{R}, N_{\phi, g}, \ast_{\mathrm{L}})$ with $N(u, v, t) = 1 - \sqrt{\min\{|u - v|, 1\}} / 4$ ($t > 0$), $\phi(r) = \frac{1}{2}\sqrt{\min\{r, 1\}}$ ($r < \infty$), $\phi(+\infty) = 1/2$, and $g(t) = 1/2$;
  - $S = \{0, 1\} \subseteq X$, constant dilation $K(t) = 1/4$, and $f(0, t) = 0$, $f(1, t) = 1/4$.
  Then $\frac{K(t)}{g(t)}(1 - M(x, y, t)) \le \frac{1}{4} < \frac{1}{2} = \phi(+\infty)$ for all $x, y \in X$, $t > 0$, and $f$ is fuzzy Lipschitz on $S \times (0, +\infty)$ with dilation $K(t) = 1/4$, yet no extension $f_{\mathrm{ext}} : X \times (0, +\infty) \to \mathbb{R}$ is fuzzy Lipschitz for any positive dilation function $K'(t) > 0$ (subdividing $[0, 1]$ into $n > \max(2 K'(1) + 1, 16 K'(1)^2 + 1)$ equal steps forces $|f_{\mathrm{ext}}(0, 1) - f_{\mathrm{ext}}(1, 1)| \le n \cdot 4(K'(1) / n)^2 = 4 K'(1)^2 / n < 1/4$).
- **Amended formal statements (`McShaneWhitneyExtension.lean`)**:
  - `Papers.arxiv_2605_00047.exists_fuzzyLipschitz_extension_of_chain_bound` assumes the chain-domination bound $|f(x, t) - f(y, t)| \le d_t(x, y)$ for all $x, y \in S$ and $t > 0$.
  - `Papers.arxiv_2605_00047.exists_fuzzyLipschitz_extension_of_subadditive_step` assumes subadditivity $\rho_t(x, z) \le \rho_t(x, y) + \rho_t(y, z)$ for all $x, y, z \in X$ and $t > 0$, which ensures $d_t = \rho_t$ on $X$ (matching the hypothesis of Corollary 6).

### 2. Example 8 (lines 320–325) & Convex-Combination Parameter Range

- **Time-argument notation in Example 8 (`main_tex` lines 322–324)**:
  Line 322 writes $1 - N_E(f(x), f(y), t) \le K(t)(1 - M(x, y, t))$ for $x, y \in S$ (omitting the second argument $t$ of $f(x, t)$ that appears on lines 325 and 331–340), and line 324 writes "for all $x, y \in X$" where the fuzzy Lipschitz condition for $f : (S, M, \cdot) \times (0, +\infty) \to (\mathbb{R}, N_E, \ast_{\mathrm{L}})$ applies to $x, y \in S$. Both are formalized cleanly with $f : S \to \mathbb{R} \to \mathbb{R}$ fuzzy Lipschitz on $S \times (0, +\infty)$ in `Papers.arxiv_2605_00047.example2_mcShaneWhitneyCombo_isFuzzyLipschitzWith`.
- **Convex-combination parameter range (`main_tex` lines 307, 328)**:
  The paper specifies $\alpha : [0, +\infty) \to [0, 1]$; in Lean, where functions have total domain `ℝ`, `mcShaneWhitneyCombo_isFuzzyLipschitzWith`, `example1_mcShaneWhitneyCombo_isFuzzyLipschitzWith`, and `example2_mcShaneWhitneyCombo_isFuzzyLipschitzWith` take `(hα : ∀ t : ℝ, 0 < t → α t ∈ Set.Icc (0 : ℝ) 1)` explicitly.

## Source & Attribution

- **Title**: *A revised and extended version of McShane-Whitney extensions for fuzzy Lipschitz maps*
- **Author(s)**: Eduardo Jiménez-Fernández, Jesús Rodríguez-López, Aurora Sánchez-Martín-Orozco, Enrique A. Sánchez-Pérez
- **Copyright**: Copyright © 2026 Eduardo Jiménez-Fernández, Jesús Rodríguez-López, Aurora Sánchez-Martín-Orozco, Enrique A. Sánchez-Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00047 (`arXiv:2605.00047v1`); DOI: https://doi.org/10.1016/j.fss.2025.109731; Fuzzy Sets and Systems 529 (2026) 109731
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a Lean 4 formalization of all definitions, remarks, extension theorems, and worked examples from `arXiv:2605.00047v1`, built on `PaperLib.Topology.FuzzyMetricSpace.Basic`, `PaperLib.Order.Lattice.TriangularNorm`, and `PaperLib.Analysis.LipschitzSelection.Extension` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live in `namespace Papers.arxiv_2605_00047`.

### Formalization Notes (`## Formalization Notes`)

- **Theorem 5**: As stated in the source preprint without a chain-domination or subadditivity condition on $\rho_t(x, y) = \phi^*\!\left(\frac{K(t)}{g(t)}(1 - M(x, y, t))\right)$, intermediate chain vertices in $X \setminus S$ can strictly decrease the chain infimum $d_t(x, y)$ below $\rho_t(x, y)$ when $\phi^*$ fails subadditivity (e.g., strictly superadditive such as $\phi^*(y) = 4 y^2$ on $[0, 1/2)$), obstructing extension. `Theorem1Counterexample.lean` proves `counterexample_theorem_1` on $X = [0, 1]$, $S = \{0, 1\}$, and `McShaneWhitneyExtension.lean` proves amended versions under chain-domination on $S$ (`exists_fuzzyLipschitz_extension_of_chain_bound`) and subadditivity of $\rho_t$ on $X$ (`exists_fuzzyLipschitz_extension_of_subadditive_step`). See `## Formalization Notes`.

## Module & Declaration Map

| Module | Source correspondence | Main Lean declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2605_00047.EuclideanFuzzyMetric` | Definition 1, Remarks 2–4, eq. (1) | `IsEuclideanFuzzyMetricSpace`, `IsLeftContEuclideanFuzzyMetricSpace`, `IsEuclideanFuzzyMetricSpace.phi_eq_zero_iff`, `phi_bddAbove`, `g_le_inv_sSup`, `rightAdjoint`, `le_rightAdjoint_comp`, `comp_rightAdjoint_le`, `galoisConnection_rightAdjoint`, `leftContReg`, `leftContReg_leftCont`, `IsFuzzyLipschitzAt`, `IsFuzzyLipschitzWith`, `IsFuzzyLipschitz`, `IsLeftContEuclideanFuzzyMetricSpace.edist_le_rightAdjoint` |
| `Papers.arxiv_2605_00047.McShaneWhitneyExtension` | Theorem 5, Corollary 6 | `stepRadius`, `mcShaneExt`, `whitneyExt`, `mcShaneWhitneyCombo`, `IsPseudoMetricStepAt`, `IsMetricStepAt`, `mcShaneExt_isFuzzyLipschitzWith`, `whitneyExt_isFuzzyLipschitzWith`, `mcShaneWhitneyCombo_isFuzzyLipschitzWith`, `exists_fuzzyLipschitz_extension_of_metric_step`, `chainPseudoDist`, `exists_fuzzyLipschitz_extension_of_chain_bound`, `exists_fuzzyLipschitz_extension_of_subadditive_step` |
| `Papers.arxiv_2605_00047.Theorem1Counterexample` | Theorem 5 boundary analysis | `ceFuzzySpace`, `ceTargetSpace`, `cePhi`, `ceMap`, `ceMap_isFuzzyLipschitzWith`, `counterexample_theorem_1` |
| `Papers.arxiv_2605_00047.Examples` | Examples 7 and 8 | `truncatedMetricFun`, `truncatedMetricSpace`, `truncatedEuclidSpace`, `truncatedEuclidPhi`, `isLeftContEuclideanFuzzyMetricSpace_truncatedEuclidSpace`, `rightAdjoint_truncatedEuclidPhi_of_lt`, `rightAdjoint_truncatedEuclidPhi_of_ge`, `isMetricStepAt_truncatedMetric`, `example1_mcShaneWhitneyCombo_isFuzzyLipschitzWith`, `expStationaryFun`, `expStationarySpace`, `isMetricStepAt_expStationary`, `example2_mcShaneWhitneyCombo_isFuzzyLipschitzWith` |
