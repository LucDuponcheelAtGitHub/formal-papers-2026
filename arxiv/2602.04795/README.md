# Maximum-Volume Nonnegative Matrix Factorization (`arXiv:2602.04795v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below apply strictly to the source manuscript (`arXiv:2602.04795v3`), formalized in `Papers.arxiv_2602_04795.Asymptotics`.

---

### 1. Appendix B Lagrangian Dual Sign and Multiplier Discrepancy (`arXiv:2602.04795v3`, Appendix B)

#### Source Location
`arXiv:2602.04795v3`, Appendix B (Lagrangian and dual derivation for the asymptotic MaxVol NMF Gram-matrix problem; numbered Appendix A in v1).

#### Description of Discrepancy
For the primal problem
$$\min_{G \in \mathbb{S}^r} -\log\det(G + \delta I) \quad \text{s.t.} \quad \langle J, G \rangle \le a, \quad G \ge 0,$$
with Lagrangian $L(G, \lambda, \nu) = -\log\det(G + \delta I) + \lambda(\langle J, G \rangle - a) - \langle \nu, G \rangle$ ($\lambda \ge 0$, $\nu \ge 0$), minimizing over $G + \delta I \succ 0$ via the Fenchel conjugate
$$f_0^*(Y) = \sup_{G + \delta I \succ 0} \bigl(\langle Y, G \rangle + \log\det(G + \delta I)\bigr) = -\log\det(-Y) - r - \delta\mathrm{tr}(Y)$$
at $Y = -(\lambda J - \nu)$ yields the dual objective
$$g_{\mathrm{repaired}}(\lambda, \nu) = -f_0^*(-(\lambda J - \nu)) - \lambda a = \log\det(\lambda J - \nu) + r - \delta\mathrm{tr}(\lambda J - \nu) - \lambda a.$$
In `arXiv:2602.04795v3`, Appendix B writes $+\delta\mathrm{tr}(\lambda J - \nu)$ instead of $-\delta\mathrm{tr}(\lambda J - \nu)$ (`appADualPaper`), and states optimal dual multipliers
$$\lambda^*_{\text{paper}} = \frac{r}{a}\left(1 + \frac{\delta}{\frac{a}{r} + \delta}\right), \qquad \nu^*_{\text{paper}} = \lambda^*_{\text{paper}} J - \frac{1}{\frac{a}{r} + \delta} I$$
with nonzero diagonal entries $\frac{r}{a}$ in $\nu^*_{\text{paper}}$. With $+\delta\mathrm{tr}(\lambda J - \nu)$, weak duality fails (for $r = a = \delta = 1$, $G = 0$, $\lambda = 10$, $\nu = 0$, the primal objective is $0$ while `appADualPaper` evaluates to $\log 10 + 1$), and at $r = a = \delta = 1$ (where $(\lambda^*_{\text{paper}}, \nu^*_{\text{paper}}) = (3/2, 1)$), the diagonal entry in $\nu^*_{\text{paper}}$ violates complementary slackness against $G^* = \frac{a}{r} J > 0$ and fails zero duality gap under the true Lagrangian dual `appADualRepaired`.

#### Lean Counterexample and Amended Theorem
- **Disproof (`Papers.arxiv_2602_04795.Asymptotics.errata_appA_dual_sign_discrepancy`)**: verifies `AppAFeasible 1 1 (0 : Matrix (Fin 1) (Fin 1) ℝ)` while `-Real.log ((0 : Matrix (Fin 1) (Fin 1) ℝ) + 1 • 1).det = 0 < appADualPaper 1 1 10 0 = Real.log 10 + 1`, and shows that at $(\lambda^*_{\text{paper}}, \nu^*_{\text{paper}}) = (3/2, 1)$, `appADualRepaired 1 1 (3 / 2) 1 = -Real.log 2 - 1 ≠ -Real.log 2`.
- **Amended Theorem (`Papers.arxiv_2602_04795.Asymptotics.appA_repaired_weak_and_strong_duality`)**: for all $r > 0$, $a > 0$, and $\delta > 0$, weak duality `appADualRepaired a delta lam nu ≤ -Real.log (G + delta • 1).det` holds globally for all $\lambda \ge 0$, $\nu \ge 0$ with $\lambda J - \nu \succ 0$ and `AppAFeasible a delta G`, and strong duality (value $-r \log(a/r + \delta)$) is attained at $\lambda^* = (a/r + \delta)^{-1}$ and $\nu^* = (a/r + \delta)^{-1}(J - I) \ge 0$.

---

### 2. Appendix C Minimization Problem: Missing Positive-Semidefiniteness Constraint and Convex Conjugate (`arXiv:2602.04795v3`, Appendix C)

#### Source Location
`arXiv:2602.04795v3`, Appendix C (minimization problem for Normalized MaxVol NMF and the following dual argument; numbered Appendix B in v1).

#### Description of Discrepancy
1. **Missing $G \succeq 0$ constraint in the Appendix C minimization problem**: For a Gram matrix $G = \widetilde{H}\widetilde{H}^\top$, $G$ is positive semidefinite in addition to satisfying $G \in \mathbb{S}^r$, $\mathrm{diag}(G) = e$, and $0 \le G_{ij} \le 1$. The stated minimization problem omits $G \succeq 0$. Without $G \succeq 0$, the symmetric tridiagonal matrix
   $$G_{\mathrm{cex}} = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 1 & 1 \\ 0 & 1 & 1 \end{pmatrix}$$
   satisfies every constraint of the stated minimization problem (`AppBFeasible (1/2) G_cex`), is not positive semidefinite (having eigenvalue $1 - \sqrt{2} < 0$), and achieves $\log\det(G_{\mathrm{cex}} + \frac{1}{2} I) = \log(3/8) < \log(7/8) = \log\det(J + \frac{1}{2} I)$.
2. **Convex Fenchel conjugate and dual direction**: In the subsequent derivation, $f_1(G) = \log\det(G + \delta I)$ is strictly concave rather than convex, so its convex Fenchel conjugate $\sup_{G + \delta I \succ 0} (\langle Y, G \rangle - \log\det(G + \delta I))$ equals $+\infty$ everywhere (taking $G = (-\delta + e^{-M}) I$ as $M \to \infty$), and minimizing the Lagrangian over $G$ cannot yield a finite nontrivial maximization dual (at $r = 2$, $\delta = 1$, $\lambda^* = 0$, $\gamma^* = \frac{1}{3} J$, $\nu^* = (-1, -1)$, and $G = I$, the stated dual expression `appBMinDualPaper` evaluates to $\log 3$, exceeding the Lagrangian value $\log 4 - 2/3$).

#### Lean Counterexamples and Amended Theorem
- **Counterexamples**:
  - `Papers.arxiv_2602_04795.Asymptotics.errata_appB_min_unconstrained_counterexample`: exhibits $G_{\mathrm{cex}} \in \mathbb{R}^{3 \times 3}$ at $\delta = 1/2$ satisfying `AppBFeasible (1/2) G_cex`, `¬ G_cex.PosSemidef`, and `Real.log (G_cex + (1/2) • 1).det = Real.log (3/8) < Real.log (J₃ + (1/2) • 1).det = Real.log (7/8)`.
  - `Papers.arxiv_2602_04795.Asymptotics.errata_appB_min_conjugate_and_duality_counterexample`: proves that the convex Fenchel conjugate of $f_1$ equals `⊤` (`+∞`) for every $r > 0$, $\delta \in \mathbb{R}$, and $Y \in \mathbb{R}^{r \times r}$, and verifies that at $r = 2$, $\delta = 1$, $\lambda^* = 0$, $\gamma^* = \frac{1}{3} J$, $\nu^* = (-1, -1)$, `appBMinDualPaper 1 0 gamma_star nu_star = Real.log 3 > appBMinLagrangian 1 1 0 gamma_star nu_star = Real.log 4 - 2 / 3`.
- **Amended Theorem (`Papers.arxiv_2602_04795.Asymptotics.appB_min_psd_unique_minimizer`)**: proves directly via spectral bounds (`0 ≤ λ_k ≤ r` from $G \succeq 0$ and $0 \le G_{ij} \le 1$, $\sum_k \lambda_k = \mathrm{tr}(G) = r$, strict concavity of $\log$ on $(0, \infty)$, and Frobenius norm equality $\mathrm{tr}(G^2) = \sum_{i,j} G_{ij}^2 = r^2$) that when `G.PosSemidef` is included alongside `AppBFeasible delta G`, $G^* = J$ is the strict global unique minimizer with optimal value $\log((r + \delta)\delta^{r-1})$.

## Source & Attribution

- **Title**: *Maximum-Volume Nonnegative Matrix Factorization*
- **Author(s)**: Olivier Vu Thanh, Nicolas Gillis
- **Copyright**: Copyright © 2026 Olivier Vu Thanh, Nicolas Gillis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.04795 (`arXiv:2602.04795v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Formalization Scope

This package formalizes in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`) the mathematical theory and optimization algorithms of Olivier Vu Thanh and Nicolas Gillis, *Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v3`).

**Covered theoretical content**:
- **Exact MaxVol NMF formulations & identifiability (Sections 2.1–2.4)**: equivalence between Maximum-Volume NMF and Minimum-Volume NMF under unit column-sum constraints (Section 2.2), dual-cone and second-order-cone Sufficiently Scattered Condition (SSC) identifiability (Definition 1 and Theorem 1), balanced orthogonal hard-clustering identifiability (Section 2.4) (`Identifiability`), and an explicit rank-3 non-separable SSC uniqueness witness (Section 2.3) (`NonSeparableWitness`).
- **Inexact MaxVol NMF, projections, `Adgrad2`, and TITAN `W`-update (Sections 2.4 & 3.1–3.2)**: inexact MaxVol NMF objective and exact Frobenius/Fréchet partial gradients, Euclidean projections onto entrywise nonnegative and column-stochastic simplex matrices, feasibility preservation across outer and inner iterations of `Adgrad2` (Algorithm 1), ADMM augmented Lagrangian equivalence for `W`, Lipschitz continuity and quadratic descent of the `W`-gradient, and TITAN inertial parameter bounds (Algorithm 2) (`AdgradAndTitan`).
- **Quartic Bregman surrogate & water-filling `H`-update (Section 3.2)**: scaled quartic-quadratic Bregman distance kernel (`1/12`-quartic lower bound, strong/strict convexity, second directional derivative) (`QuarticBregmanKernel`), second-order relative smoothness and majorization of the ADMM augmented Lagrangian and its `H`-subproblem surrogate (`BregmanSurrogate`), existence and uniqueness of subproblem minimizers, closed-form KKT water-filling characterization (Corollary 1), and fixed-point dual multiplier update (Algorithm 3) (`BregmanWaterFilling`).
- **Closed-form ADMM `Y` and dual updates (Section 3.2)**: scalar and spectral log-det proximal operators $\Phi_\gamma^+$, positive definiteness, algebraic resolvent identity, strict global optimality on the positive-definite cone for the ADMM `Y`-subproblem, and symmetry preservation of the dual multiplier update (`AdmmClosedFormY`).
- **Normalized MaxVol NMF (Section 4 & Section 4.1)**: row-wise $\ell_2$-normalized factor $\widetilde{H}$, unit-diagonal / positive-semidefinite / $[0, 1]$-entry structural properties of $\widetilde{H}\widetilde{H}^\top$, exact Fréchet and Frobenius partial gradients with respect to $H$, and the `Adgrad2` specialization onto entrywise nonnegative factors (`NormalizedMaxVol`).
- **Large-$\lambda$ asymptotics, Lagrangian duality, and volume criterion range (Section 4, Appendix B & Appendix C)**: Fenchel conjugate of $-\log\det(G + \delta I)$, large-$\lambda$ asymptotics and repaired weak/strong duality for MaxVol NMF (Appendix B), large-$\lambda$ asymptotics and weak/strong duality for Normalized MaxVol NMF maximization, volume criterion range $\log((r + \delta)\delta^{r-1}) \le \log\det(\widetilde{H}\widetilde{H}^\top + \delta I) \le r\log(1 + \delta)$ with lower- and upper-endpoint attainment witnesses, and repaired positive-semidefinite minimization for Normalized MaxVol NMF (Section 4 & Appendix C) (`Asymptotics`).

**Out of scope / source discrepancies**:
- Empirical numerical benchmarks and wall-clock/clustering evaluations on synthetic and hyperspectral datasets (Sections 3.3 and 5) are empirical experiments outside the scope of formal deductive proof.
- Discrepancies in the stated dual sign/multipliers of Appendix B and in the missing positive-semidefiniteness constraint and concave conjugate in the Appendix C minimization problem are documented with compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Module Mapping

| Source Section (`arXiv:2602.04795v3`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Umbrella export | `Papers.arxiv_2602_04795` | Re-exports all nine formalization modules |
| Sections 2.1–2.4 (Formulations, Def. 1, Thm. 1 & Clustering) | `Papers.arxiv_2602_04795.Identifiability` | `IsExactMinVolSol`, `IsExactMaxVolSol`, `exactMinVolSol_iff_exactMaxVolSol`, `SatisfiesSSC`, `isExactMaxVolSol_of_satisfiesSSC1`, `uniqueMaxVol`, `balanced_hard_clustering_of_mul_transpose_eq_smul_one` |
| Section 2.3 (Non-Separable Rank-3 SSC Uniqueness Witness) | `Papers.arxiv_2602_04795.NonSeparableWitness` | `nonSepSSCMatrix`, `nonSepSSCMatrix_mem_colStochasticSet`, `not_separable_nonSepSSCMatrix`, `rank_nonSepSSCMatrix`, `satisfiesSSC_nonSepSSCMatrix`, `exists_nonSeparable_uniqueMaxVol_witness` |
| Sections 2.4 & 3.1–3.2 (Inexact Objective, `Adgrad2` Alg. 1, TITAN Alg. 2) | `Papers.arxiv_2602_04795.AdgradAndTitan` | `inexactMaxVolObj`, `hasGradientAt_inexactMaxVolObj_W`, `hasGradientAt_inexactMaxVolObj_H`, `simplexMatProj`, `exists_simplexMatProj_eq_max`, `adgrad2OuterStep_feasible`, `adgrad2_iterate_feasible`, `admmLagrangian`, `titanBeta_mem_Ico`, `titanStepW_nonneg` |
| Section 3.2 (Defs. 2–3, Quartic-Quadratic Bregman Kernel) | `Papers.arxiv_2602_04795.QuarticBregmanKernel` | `quarticSurrogateKernel`, `quarticSurrogateKernelGrad`, `hasFDerivAt_quarticSurrogateKernel`, `bregmanDivergence_quarticSurrogateKernel_ge_twelfth`, `secondDeriv_quarticSurrogateKernel_eq`, `strongConvexOn_quarticSurrogateKernel`, `strictConvexOn_quarticSurrogateKernel` |
| Section 3.2 (ADMM Quartic Surrogate & Relative Smoothness) | `Papers.arxiv_2602_04795.BregmanSurrogate` | `quarticFidelity_le_bregman`, `isRelativelySmoothOn_quarticFidelity`, `admmHSurrogate`, `admmLagrangian_le_admmHSurrogate`, `secondDeriv_admmHSurrogate_eq`, `secondDeriv_admmHSurrogate_le`, `admmLagrangian_le_bregman`, `isRelativelySmoothOn_admmHSurrogate`, `isRelativelySmoothOn_admmLagrangian` |
| Section 3.2 (KKT Water-Filling Update Cor. 1 & Alg. 3) | `Papers.arxiv_2602_04795.BregmanWaterFilling` | `admmHSubproblemQ`, `admmHSubproblemObj`, `existsUnique_isMinOn_admmHSubproblemObj`, `bregUpdateH_form`, `bregUpdateH_form_of_kkt`, `bregUpdateH_kkt_iff`, `existsUnique_simplexProj_multiplier`, `simplexProjMultiplier_spec`, `admmHFixedPointStep_fixed_isMinOn` |
| Section 3.2 (Closed-Form ADMM `Y` & Dual Updates) | `Papers.arxiv_2602_04795.AdmmClosedFormY` | `PhiGammaPlus`, `posDef_PhiGammaPlus`, `smul_inv_PhiGammaPlus`, `isStrictMinOn_logDetProx_PhiGammaPlus`, `admmYUpdate`, `isStrictMinOn_admmYSubproblem`, `existsUnique_isMinOn_admmYSubproblem`, `admmLambdaUpdate` |
| Sections 4 & 4.1 (Normalized MaxVol NMF, Gradient & `Adgrad2`) | `Papers.arxiv_2602_04795.NormalizedMaxVol` | `rowNormalize`, `rowNormalize_gram_diag`, `rowNormalize_gram_posSemidef`, `rowNormalize_gram_entry_bounds`, `normMaxVolObj`, `normMaxVolGradH`, `hasFDerivAt_rowNormalize_row`, `hasGradientAt_normMaxVolObj_H`, `hasFDerivAt_normMaxVolObj_H`, `nMaxVolAdgrad2_iterate_nonneg` |
| Section 4 & Appendices B–C (Asymptotics, Volume Range & Duality) | `Papers.arxiv_2602_04795.Asymptotics` | `f0Conjugate_eq_of_neg_posDef`, `appA_unique_minimizer`, `appA_repaired_weak_and_strong_duality`, `appB_max_unique_minimizer_negLogDet`, `appB_max_weak_and_strong_duality`, `appB_min_psd_unique_minimizer`, `normMaxVol_volume_range`, `exists_rowNormalize_gram_eq_allOnes`, `exists_rowNormalize_gram_eq_one` |
