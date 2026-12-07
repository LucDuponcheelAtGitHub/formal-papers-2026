# Enhanced Attenuation Modelling for Multispectral Computed Tomography

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Jürgen Jeschke and Dirk Lorenz**, *Enhanced attenuation modelling for multispectral computed tomography*, `arXiv:2609.25926` (accepted manuscript, `article_revised.tex`; published in *Sensing and Imaging* 186, Springer Nature, 2026, DOI: https://doi.org/10.1007/s11220-026-00873-w).

## Formalization Notes

Source version inspected: `arXiv:2609.25926` (`article_revised.tex`).

All items below concern compiled mathematical statements in `article_revised.tex` and are accompanied by machine-checked counterexamples in `Papers/arxiv_2609_25926/AlgorithmAndExamples.lean` on the canonical carriers under the paper's standing assumptions.

### 1. Dimension Condition $n_{\mathrm{bin}} \ge 2$ in Lemma 3.3 (`lem:surjectivity`)

- **Location**: Section 3.1, Lemma 3.3 (`\label{lem:surjectivity}`, `article_revised.tex`, lines 492–512).
- **Source statement**: For $n_{\mathrm{bin}} = n_{\mathrm{spec}}$ and sensitivity functions satisfying $\int_{I_i} s_b(E)\,dE \neq 0 \iff b \le i$, for every $\tilde{y}_{n_{\mathrm{bin}}} \in \mathbb{R}_{>0}$ there exist $\tilde{y}_1, \dots, \tilde{y}_{n_{\mathrm{bin}}-1} \in \mathbb{R}_{>0}$ such that $(\tilde{y}_1, \dots, \tilde{y}_{n_{\mathrm{bin}}}) \notin \mathrm{Im}(\Psi)$ and $y_1 > \tilde{y}_1, \dots, y_{n_{\mathrm{bin}}-1} > \tilde{y}_{n_{\mathrm{bin}}-1}$ for all $y \in \mathrm{Im}(\Psi)$ with $y_{n_{\mathrm{bin}}} = \tilde{y}_{n_{\mathrm{bin}}}$.
- **Note**: When $n_{\mathrm{bin}} = n_{\mathrm{spec}} = 1$, the index set $\{1, \dots, n_{\mathrm{bin}} - 1\}$ of earlier bins is empty, and the single-interval bin-reading map $\Psi_1(v_1) = \int_{I_1} s_1(E)\exp(-E^{-c} v_1)\,dE$ is a bijection from $\mathbb{R}$ onto $\mathbb{R}_{>0}$ (indeed a $C^1$ diffeomorphism by Theorem 3.1, since $b \le i$ coincides with $b = i$ on $\{1\}$). Consequently no $\tilde{y}_1 \in \mathbb{R}_{>0}$ lies outside $\mathrm{Im}(\Psi)$.
- **Formalization & counterexample**: `lem_surjectivity` in `Papers/arxiv_2609_25926/BinUniqueness.lean` adds the hypothesis `hn : 2 ≤ n`. Positive surjectivity for $n = 1$ is proved generally in `binReading_surjective_of_n_eq_one` (`BinUniqueness.lean`) and instantiated concretely in `errata_lem_surjectivity_counterexample_n_eq_one` (`AlgorithmAndExamples.lean`).

### 2. Sub-Edge Sensitivity Integral $\int_0^{E_1} s_b(E)\,dE$ in `eq:new-Phi`, `eq:Phi_Psi_A`, and `eq:calcA`

- **Location**: Section 2, equations `\eqref{eq:new-MSCT-forward-model}`–`\eqref{eq:Phi_Psi_A}` (`article_revised.tex`, lines 293–326), and Section 4, equation `\eqref{eq:calcA}` (`article_revised.tex`, lines 679–682).
- **Source statement**: Substituting the piecewise attenuation spectrum $\mu_m(E) = E^{-c}\sum_{i=1}^{n_{\mathrm{spec}}} a_m^{(i)} \mathbf{1}_{I_i}(E)$ into $\Phi_b(z) = \int_0^{E_{\max}} s_b(E)\exp(-\sum_m \mu_m(E) z_m)\,dE$ (`\eqref{eq:Phi}`) yields $\Phi_b(z) = \sum_{i=1}^{n_{\mathrm{spec}}} \int_{I_i} s_b(E)\exp(-E^{-c}\sum_m a_m^{(i)} z_m)\,dE$ (`\eqref{eq:new-Phi}`), i.e. $\Phi(z) = \Psi(Az)$ (`\eqref{eq:Phi_Psi_A}`), and in the invertible ideal case $a_m^{(i)} = (\Psi^{-1}(\Phi(e_m)))_i$ (`\eqref{eq:calcA}`).
- **Note**: Because $\bigcup_{i=1}^{n_{\mathrm{spec}}} I_i = [E_1, E_{\max})$ omits the sub-edge energy interval $[0, E_1)$ where $\mu_m(E) = 0$ and $\exp(0) = 1$, the exact identity is
  $$\Phi_b(z) = \int_0^{E_1} s_b(E)\,dE + \Psi_b(Az).$$
  Therefore $\Phi(z) = \Psi(Az)$ and $a_m^{(i)} = (\Psi^{-1}(\Phi(e_m)))_i$ require $\int_0^{E_1} s_b(E)\,dE = 0$ (sensitivity supported above the lowest binding energy $E_1$). Notably, Theorems 3.6 and 3.7 (`theo:bin_sinogram_decomposition_ideal` and `theo:bin_sinogram_decomposition_non_ideal`) remain valid for the full integral $\Phi$ even without $\int_0^{E_1} s_b(E)\,dE = 0$, because the $z$-independent constant $\int_0^{E_1} s_b(E)\,dE$ cancels in $\Phi(z) = \Phi(\tilde{z})$.
- **Formalization & counterexample**: `binSinogram_piecewiseAttenuation_eq_subinterval_add_binReading` (`ForwardModel.lean`) proves the general identity with the $\int_0^{E_1} s_b$ offset, `binSinogram_piecewiseAttenuation_eq_binReading` (`ForwardModel.lean`) and `calibrationMatrix_eq_of_ideal` (`AlgorithmAndExamples.lean`) include the explicit hypothesis $\int_0^{E_0} s_b = 0$, `SinogramDecomposition.lean` proves Theorems 3.6 and 3.7 for full `binSinogram` without assuming $\int_0^{E_0} s_b = 0$, and `errata_subinterval_offset_counterexample` (`AlgorithmAndExamples.lean`) exhibits a concrete system where $\Phi(z) \neq \Psi(Az)$.

### 3. Piecewise Shell-Coefficient Set in `eq:material-attenuation-spectrum`

- **Location**: Section 2, equation `\eqref{eq:material-attenuation-spectrum}` (`article_revised.tex`, lines 285–288).
- **Source statement**: Rewriting the K/L/M shell model `\eqref{eq:material-attenuation-spectrum-shells}` over the combined spectral intervals $I_1, \dots, I_{n_{\mathrm{spec}}}$ gives $\mu_m(E) = E^{-c} \sum_{i=1}^{n_{\mathrm{spec}}} a_m^{(i)} \mathbf{1}_{I_i}(E)$ with $a_m^{(i)} \in \{a_m^{(K)}, a_m^{(K)} + a_m^{(L)}, a_m^{(K)} + a_m^{(L)} + a_m^{(M)}\}$.
- **Note**: Two edge cases arise:
  1. When $n_{\mathrm{mat}} \ge 2$ and material $m$'s lowest binding energy exceeds the global minimum $E_1$ of all materials' binding energies, $a_m^{(1)} = 0$ on $I_1$, so $0$ must be included in the coefficient set.
  2. Physically, electron binding energies satisfy $E_m^{(M)} < E_m^{(L)} < E_m^{(K)}$ (the M shell has the lowest binding energy and the K shell the highest), under which the cumulative active-shell sums take values in $\{0, a_m^{(M)}, a_m^{(M)} + a_m^{(L)}, a_m^{(K)} + a_m^{(L)} + a_m^{(M)}\}$ rather than starting from $a_m^{(K)}$.
- **Formalization & counterexample**: `materialEnergyMatrixOfShells` and `shellAttenuation_eq_piecewiseAttenuation` (`ForwardModel.lean`) define $a_m^{(i)}$ for arbitrary shell orderings without restricting to the three-element set, `materialEnergyMatrixOfShells_mem_ordered` (`ForwardModel.lean`) records the three-element membership under $E_m^{(K)} \le E_i$ and $E_m^{(L)} \le E_m^{(M)}$, and `errata_shell_coefficients_counterexample` (`AlgorithmAndExamples.lean`) verifies both discrepancies on concrete positive shell parameters.

## Source & Attribution

- **Title**: *Enhanced attenuation modelling for multispectral computed tomography*
- **Author(s)**: Jürgen Jeschke, Dirk Lorenz
- **Copyright**: Copyright © 2026 Jürgen Jeschke, Dirk Lorenz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.25926 (`arXiv:2609.25926v2`); DOI: https://doi.org/10.1007/s11220-026-00873-w; *Sensing and Imaging*, 186, Springer Nature, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All formalized definitions, lemmas, theorems, algorithms, and concrete examples in `Papers.arxiv_2609_25926` are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** external `megatheorem` axioms and **zero** assumed open-conjecture hypotheses.

- **Formalized scope**:
  - **Section 1.1 & Section 2 (`ForwardModel.lean`)**: Continuous parallel-beam MSCT forward model on `MeasureTheory.planarRadonTransform`, bin-sinogram map $\Phi$ (`binSinogram`), Fréchet derivative and Jacobian of $-\ln \Phi$ (`hasFDerivAt_negLogBinSinogram`), photoelectric K/L/M-shell attenuation spectra (`shellAttenuation`), spectral interval partition (`spectralInterval`), piecewise inverse-power spectra (`piecewiseAttenuation`), material-energy matrix $A$ (`materialEnergyMatrixOfShells`), nonlinear bin-reading map $\Psi$ (`binReading`), Compton-extended model (`comptonBinReading`), exact sub-edge decomposition $\Phi_b(z) = \int_0^{E_0} s_b(E)\,dE + \Psi_b(Az)$, and equivalence of the sinogram-space (Approach 1) and image-space (Approach 2) three-step representations via linearity of the planar Radon transform.
  - **Section 3.1 (`BinDiffeomorphism.lean`, `BinUniqueness.lean`)**: Global $C^1$ diffeomorphism $\Psi : \mathbb{R}^n \simeq_{C^1} \mathbb{R}_{>0}^n$ under ideal non-overlapping bin sensitivities (`theo:diffeomorph_ideal`) via the finite-dimensional Hadamard global inverse function theorem on $\ln \circ \Psi$; injectivity under triangular overlap (`theo:uniqueness_ideal`); non-surjectivity onto $\mathbb{R}_{>0}^n$ for $2 \le n$ and explicit positive lower bounds on earlier bins (`lem:surjectivity` and line 513); overdetermined uniqueness (`theo:uniqueness_overdetermined`); and underdetermined tail uniqueness (`theo:uniqueness_underdetermined`).
  - **Section 3.2 (`SinogramDecomposition.lean`)**: Reduced material-energy submatrix $A^{(k)}$ (`reducedMatrix`) and global uniqueness/injectivity of both $\Psi \circ A$ and the full `binSinogram` map $\Phi$ in the ideal and non-ideal tail-covered regimes (`theo:bin_sinogram_decomposition_ideal`, `theo:bin_sinogram_decomposition_non_ideal`).
  - **Section 4 (`AlgorithmAndExamples.lean`)**: Strict antitonicity and strict convexity of the 1D single-interval exponential integral (`strictConvexOn_binIntervalEval`), the recursive bin-decomposition peeling algorithm (`alg:RecursiveBinDecomposition`) and its exact recovery theorem, Euclidean least-squares left-inversion of $A^{(k)}$ via `Matrix.IsLeastSquaresSol` and `Matrix.pinv`, the basis calibration identity (`eq:calcA`), verification of the $3 \times 2$ iodine–gadolinium detector configuration, joint non-vacuity inhabitation, and counterexamples accompanying `## Formalization Notes`.
- **Empirical / numerical scope note**: Simulated noisy $180 \times 1024$ phantom sinogram reconstructions, discrete cosine-filtered backprojection plots, and visual profile comparisons in Figures 1–11 of Section 4 are numerical illustrations rather than mathematical theorems; the mathematical components of Section 4 (`alg:RecursiveBinDecomposition`, 1D strict convexity, least-squares inversion, `eq:calcA`, and injectivity of the iodine–gadolinium model) are formalized completely.

## Module Structure

| File | Main Contents |
|:--- |:--- |
| `Papers/arxiv_2609_25926.lean` | Umbrella export module for `Papers.arxiv_2609_25926` |
| `Papers/arxiv_2609_25926/ForwardModel.lean` | MSCT forward model, log-sinogram Jacobian, K/L/M shell model, $\Phi = \Psi \circ A$ factorization, Compton extension, Approach 1 = Approach 2 |
| `Papers/arxiv_2609_25926/BinDiffeomorphism.lean` | Open positive orthant manifold, diagonal Jacobian and properness of $\ln \circ \Psi$, Hadamard global inverse proof of Theorem 3.1 |
| `Papers/arxiv_2609_25926/BinUniqueness.lean` | Theorems 3.2, 3.4, 3.5, amended Lemma 3.3 ($2 \le n$), and generalized single-index lower bound |
| `Papers/arxiv_2609_25926/SinogramDecomposition.lean` | Reduced matrix $A^{(k)}$, sub-edge offset cancellation, and Theorems 3.6 & 3.7 |
| `Papers/arxiv_2609_25926/AlgorithmAndExamples.lean` | Strict convexity, Algorithm 1 (`recursiveBinDecomp`) exact recovery, least-squares recovery, `eq:calcA`, iodine–gadolinium verification, and `## Formalization Notes` counterexamples |

See `## Formalization Notes` for formalization notes and statement discrepancies documented during verification.
