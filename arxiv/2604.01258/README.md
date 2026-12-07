# RBF Kernel Parameter Formula for Data Classification Methods (`arXiv:2604.01258v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, derivations, and theorems from Lakhdar Remaki, *RBF Kernel Parameter Formula for Data Classification Methods* (`arXiv:2604.01258v1`, `RBF-arxive-v2.tex`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Notes on statement discrepancies between the compiled preprint `RBF-arxive-v2.tex` (`arXiv:2604.01258v1`) and the formalized Lean 4 statements.

1. **Maximization vs. minimization of $G(\overline{\gamma}(\lambda))$ with respect to $\lambda$ (`RBF-arxive-v2.tex`, Section 3.2, lines 320–341)**:
   - *Source text*: After evaluating $G(\overline{\gamma}(\lambda)) = 2\sqrt{\lambda(1-\lambda)}\,\frac{D_{\max}}{d_{\min}}$ (Equation (22)), lines 320–321 state *"We then minimize the resulting function with respect to $\lambda$"*, differentiate with respect to $\lambda$ (with a typographical label *"with respect to $\gamma$"* at line 327) to obtain $\frac{dG(\overline{\gamma}(\lambda))}{d\lambda} = \frac{-2\lambda + 1}{\sqrt{\lambda(1-\lambda)}}\frac{D_{\max}}{d_{\min}} = 0$ (Equations (23)–(24)), and conclude $\lambda = 1/2$ (Equation (25)).
   - *Formalization note*: On $(0, 1)$, $\lambda \mapsto 2\sqrt{\lambda(1-\lambda)}\,\frac{D_{\max}}{d_{\min}}$ is strictly concave, so its unique stationary point $\lambda = 1/2$ is its **unique global maximum** (attaining the minimax saddle-point value $\max_{\lambda \in (0,1)} \min_{\gamma > 0} G(\lambda, \gamma) = \frac{D_{\max}}{d_{\min}}$ and equalizing the two objectives $G_1(\overline{\gamma}) = G_2(\overline{\gamma})$), whereas $\inf_{\lambda \in (0,1)} G(\overline{\gamma}(\lambda)) = 0$ as $\lambda \to 0^+$ or $\lambda \to 1^-$. We prove global maximization (`dmmParetoValue_le_half`, `dmmParetoValue_lt_half`), saddle-point optimality (`dmm_saddlePoint`), and a concrete counterexample at $\lambda = 1/10$ (`twoClassWitness_paretoValue_not_minimized_at_half`, where $G(\overline{\gamma}(1/10)) = 3/10 < 1/2 = G(\overline{\gamma}(1/2))$).

2. **Open interval $\lambda \in (0, 1)$ vs. closed interval $\lambda \in [0, 1]$ (`RBF-arxive-v2.tex`, Section 3.2, lines 312–318)**:
   - *Source text*: Line 318 states that $\overline{\gamma}(\lambda) = \sqrt{\frac{1-\lambda}{\lambda D_{\max}^2 d_{\min}^2}}$ (Equation (20)) corresponds to a true minimum for all $\lambda \in [0, 1]$.
   - *Formalization note*: At $\lambda = 0$ the denominator in $\overline{\gamma}(\lambda)$ vanishes, and at $\lambda = 1$ one obtains $\overline{\gamma}(1) = 0$, where $G_2(\gamma) = (\gamma d_{\min}^2)^{-1}$ is singular. Restricting to $\lambda \in (0, 1)$ ensures $\overline{\gamma}(\lambda) > 0$.

3. **Distinct-class restriction $l \ne k$ in $d_{\min}$ (`RBF-arxive-v2.tex`, Section 3.2, Equation (11))**:
   - *Source text*: Equation (11) writes $\overline{d}_{\min}^2(\gamma) = \min_{l,k}\{\overline{d}_{l,k}^2(\gamma)\}$ without explicitly specifying $l \ne k$.
   - *Formalization note*: Including diagonal pairs $l = k$ gives $d_{k,k} = 0$ for every nonempty class (`setDist_self_eq_zero`), making $d_{\min} = 0$ and causing division by zero in $\overline{\gamma} = (D_{\max} d_{\min})^{-1}$. We restrict `minSetDist` and `rmsInterClassDist` to distinct class pairs $l \ne k$ (`distinctClassPairs`).

4. **Summation index and display typos (`RBF-arxive-v2.tex`, Section 2.3 Equation (8) & Section 3.2 lines 209–248)**:
   - In Equation (8) (line 149), the fourth term is written $(\frac{1}{N^2}\sum_{k=1}^N \sum_{j=1}^N K_{l,j})\sum_{k=1}^N V^i_l$, reusing dummy index $k$ and leaving $l$ unbound in the double sum; we formalize the corrected double sum $(\frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j})\sum_{l=1}^N V^i_l$ (`kosCoord`), matching the centered kernel inner product (`kosCoord_eq_sum_centeredCrossVec`).
   - In Section 3.2, lines 209 and 216 print $\|\varPhi(X_j)-\varPhi(X_j)\|^2$ for $\|\varPhi(X_i)-\varPhi(X_j)\|^2$, line 222 prints $D_k^2(\gamma)$ for the $\gamma$-independent attribute diameter $D_k^2$, and line 248 prints $2 - 2e^{\gamma D_{\max}^2}$ missing the minus sign in the exponent ($2 - 2e^{-\gamma D_{\max}^2}$).

5. **Missing class-mean centering in the KOS subspace distance norm (`RBF-arxive-v2.tex`, Section 2.3, Equations (9)–(10), lines 154–160)**:
   - *Source text*: After defining the centered POD correlation matrix $M_k = H_N K_k H_N$ (Equation (7)) and the centered projection coordinates $\alpha_i^k = \langle u_i, \phi(\widehat{X}) - \mu \rangle$ (Equation (8), where $\mu = \frac{1}{N}\sum_{l=1}^N \phi(X_l)$), Step 6 defines $\mathrm{dis}(\widehat{Y}, F) = \sqrt{\|\widehat{Y}\|^2 - \sum_{i=1}^N \alpha_i^2}$ (Equation (9)) with $\|\widehat{Y}\|^2 = \phi(\widehat{X})\phi(\widehat{X}) = K(\widehat{X}, \widehat{X})$ (Equation (10)).
   - *Formalization note*: Because the coordinates $\alpha_i^k$ project the centered feature vector $\phi(\widehat{X}) - \mu$ onto the centered POD subspace $F$, the squared norm $\|\widehat{Y}\|^2$ in Equation (10) must likewise be centered: $\|\phi(\widehat{X}) - \mu\|^2 = K(\widehat{X}, \widehat{X}) - \frac{2}{N}\sum_{j=1}^N K(X_j, \widehat{X}) + \frac{1}{N^2}\sum_{r=1}^N \sum_{j=1}^N K_{r,j}$ (`centeredSelfNormSq`). With the uncentered $K(\widehat{X}, \widehat{X})$, the difference $K(\widehat{X}, \widehat{X}) - \sum_i (\alpha_i^k)^2$ can be strictly negative for valid RBF Mercer kernels: we prove an explicit 4-point RBF counterexample in $\mathbb{R}^3$ (`kosSubspaceDistSq_uncentered_neg_counterexample`, taking $\gamma = 1$, $X = \{(1/10,0,0), (0,1/10,0), (0,0,1/10), (10,10,10)\}$, and $\widehat{X} = X_3$). Using `centeredSelfNormSq` restores the exact Pythagorean subspace-distance identity (`kosSubspaceDistSq_centered_eq_norm_sq`) and unconditional Bessel nonnegativity (`kosSubspaceDistSq_nonneg`, witnessed in `kosSubspaceDistSq_nonneg_witness`).

## Source & Attribution

- **Title**: *RBF Kernel Parameter Formula for Data Classification Methods*
- **Author(s)**: Lakhdar Remaki
- **Copyright**: Copyright © 2026 Lakhdar Remaki (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.01258 (`arXiv:2604.01258v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algebraic identities, and optimization derivations in Sections 2 and 3 of `RBF-arxive-v2.tex` under standard Lean axioms:

- **Feature-space geometry (`FeatureGeometry.lean`)**: Radial Basis Function (RBF) kernel $K_\gamma(x,y) = \exp(-\gamma\,\mathrm{dist}(x,y)^2)$, Gaussian kernel reparameterization $\gamma = (2\sigma^2)^{-1}$, feature-space distance identity $\|\Phi(x)-\Phi(y)\|^2 = 2 - 2\exp(-\gamma\,\mathrm{dist}(x,y)^2)$, and exact feature-space formulas $\overline{D}_k(\gamma)^2 = 2 - 2\exp(-\gamma D_k^2)$, $\overline{d}_{l,k}(\gamma)^2 = 2 - 2\exp(-\gamma d_{l,k}^2)$, $\overline{D}_{\max}(\gamma)^2 = 2 - 2\exp(-\gamma D_{\max}^2)$, and $\overline{d}_{\min}(\gamma)^2 = 2 - 2\exp(-\gamma d_{\min}^2)$ across distinct classes.
- **Dual Min-Max (DMM) optimization (`DualMinMaxOptimization.lean`)**: Monotonicity reduction of the feature-space diameter and inter-class distance objectives (Equations (12)–(17)), first and second derivative analysis of the scalarized objective $G(\lambda, \gamma) = \lambda \gamma D_{\max}^2 + (1-\lambda)(\gamma d_{\min}^2)^{-1}$ (Equations (18)–(21)), unique global minimization at $\overline{\gamma}(\lambda) = \sqrt{(1-\lambda)/(\lambda D_{\max}^2 d_{\min}^2)}$, evaluation $G(\overline{\gamma}(\lambda)) = 2\sqrt{\lambda(1-\lambda)}\,(D_{\max}/d_{\min})$ (Equation (22)), saddle-point / minimax optimality at $\lambda = 1/2$ (Equations (23)–(25)), closed-form DMM formulas $\overline{\gamma} = (D_{\max} d_{\min})^{-1}$ and $\overline{\sigma} = \sqrt{\frac{1}{2} D_{\max} d_{\min}}$ (Equations (26)–(27)), and the root-mean-square inter-class distance relaxation $d_{\mathrm{av}}$ with $d_{\min} \le d_{\mathrm{av}}$ and $\overline{\gamma}_{\mathrm{av}} \le \overline{\gamma}$ (Equations (28)–(29)).
- **SVM & KOS subspace foundations (`KernelSubspace.lean`)**: Hard-margin SVM separation bound $\mathrm{dist}(x_i, x_j) \ge 2/\|w\|$, soft-margin primal objective nonnegativity, KOS double-centered correlation matrix $M_k = H_N K_k H_N$ (symmetry, idempotent centering, and positive semidefiniteness for Mercer kernel Gram matrices), centered projection coordinates $\alpha_i^k$, centered self-norm $\|\phi(\widehat{X}) - \mu\|^2$, Pythagorean subspace-distance identity and Bessel nonnegativity $\|\phi(\widehat{X}) - \mu\|^2 - \sum_i (\alpha_i^k)^2 \ge 0$, and an explicit 4-point RBF counterexample showing that the uncentered difference $K(\widehat{X},\widehat{X}) - \sum_i (\alpha_i^k)^2$ can be negative.

Section 4 of the preprint reports empirical accuracy, precision, and CPU runtime benchmarks on 14 LIBSVM/OpenML datasets (Tables 1–3) and is outside the scope of formal mathematical proof. Minor statement discrepancies in Sections 2.3 and 3.2 are documented with formal counterexamples in `## Formalization Notes`.

## Module Structure

- `Papers/arxiv_2604_01258/FeatureGeometry.lean`: Kernels, RBF feature maps, and metric diameter / inter-class distance transformations.
- `Papers/arxiv_2604_01258/DualMinMaxOptimization.lean`: DMM scalarized optimization, derivatives, saddle-point characterization, closed-form parameter formulas, RMS relaxation, and concrete `EuclideanSpace ℝ (Fin 2)` instantiation.
- `Papers/arxiv_2604_01258/KernelSubspace.lean`: Hard-margin SVM separation, KOS centered kernel subspace algebra, repaired centered subspace distance identity, and 4-point RBF counterexample.
