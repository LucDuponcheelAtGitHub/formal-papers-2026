# NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm Regularization (`arXiv:2609.26675v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalizing Ren-Cang Li, Li Wang, Lei-Hong Zhang, and Zhaojun Bai, *NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm Regularization* (`arXiv:2609.26675v1`, `NEPvL21rep.tex`) surfaced five mathematical discrepancies between compiled statements in the preprint and the formal theorems under the paper's stated assumptions. Each item below is accompanied by a machine-checked counterexample under all standing hypotheses and a formally proved sharp statement.

---

### 1. Theorem 2.2(b) (lines 683–696): Missing Nonnegativity Hypothesis on $\psi_i$ in Preamble

- **Source statement**: Unlike Theorem 3.1 (lines 868–890), where the condition $\psi_i(T_0(P)) \ge 0$ for every non-equality atomic index $i$ is placed in the theorem preamble so that it applies to both (a) and (b), Theorem 2.2 places that condition only inside part (a), leaving part (b) without it.
- **Counterexample (`thm_main_NEPv_cvx_part_b_counterexample` in `Papers/arxiv-2609.26675/AtomicTraces.lean`)**: Take $n = 2$, $k = 1$, $A = \mathrm{diag}(2, 1) \succeq 0$, the inequality-type atomic function $T_0(P)_0 = \mathrm{tr}((P^\top A P)^2)$ on $\mathbb{P} = \mathbb{O}^{2 \times 1}$, and the convex linear outer function $\psi(x) = -x_0$ ($\psi_0(x) = -1 < 0$). The global maximizer of $\psi \circ T_0$ on $\mathbb{O}^{2 \times 1}$ is $P_* = [0, 1]^\top$, which yields $H(P_*) = \mathrm{diag}(0, -4)$ and compression eigenvalue $(P_*^\top H(P_*) P_*)_{0,0} = -4$, whereas the largest eigenvalue of $H(P_*)$ is $0$.
- **Amended formalization**: `isMaxOn_comp_convex_imp_isNEPvSolution_and_eigenvalues₀_eq` in `Papers/arxiv-2609.26675/NEPvCore.lean` assumes `0 ≤ partialDeriv ψ i (T₀ P)` for every index with `¬ isEq i`.

---

### 2. Regularized MAXBET Outer Function (Eq. (6.2), line 1551): Sign Typo on $x_1$

- **Source statement**: Subsection 6.1 defines $g(P) = \mathrm{tr}(P^\top A P) + 2\,\mathrm{tr}(P^\top D)$ in Eq. (6.1) (line 1533), and then in Eq. (6.2) (line 1551) writes $\psi(x) = -x_1 + 2 x_2$ for $T_0(P) = [\mathrm{tr}(P^\top A P),\, \mathrm{tr}(P^\top D)]^\top$.
- **Counterexample (`maxbet_typo_outerFn_counterexample` in `Papers/arxiv-2609.26675/LearningObjectives.lean`)**: With $n = 2$, $k = 1$, $A = I_2$, $D = 0$, and $P = [1, 0]^\top \in \mathbb{O}^{2 \times 1}$, the printed formula gives $(\psi \circ T_0)(P) = -1 \ne 1 = g(P)$.
- **Amended formalization**: `maxbetOuterFn` defines $\psi(x) = x_1 + 2 x_2$, for which `maxbetOuterFn_comp_traceMap` proves `maxbetOuterFn ∘ maxbetTraceMap A D = maxbetObj A D` and yields the MAXBET NEPv matrix Eq. (6.4) with $+2 A$.

---

### 3. Section 6 Intro Claim (lines 1526–1527): Maximizer Membership $P_* \in \mathbb{O}_{D+}^{n \times k}$

- **Source statement**: Lines 1526–1527 assert that for every concrete objective in Section 6, the condition $P_* \in \mathbb{P}$ in Theorem 3.1(b) can be removed because every global maximizer $P_*$ on $\mathbb{O}^{n \times k}$ automatically satisfies $P_* \in \mathbb{P}$ (where $\mathbb{P} = \mathbb{O}_{D+}^{n \times k}$). This holds for MAXBET (`mem_stiefelPosSelectorSet_of_isMaxOn_maxbet`), where $\mathrm{tr}(P^\top D)$ enters linearly without a square, but fails for $\Theta$TR and OCCA, whose numerator $(\mathrm{tr}(P^\top A_2 P) + \mathrm{tr}(P^\top D))^2$ is invariant under $P \mapsto -P$ whenever $\mathrm{tr}(P^\top A_2 P) = 0$.
- **Counterexample (`occa_maximizer_not_mem_stiefelPosSelectorSet_counterexample` in `Papers/arxiv-2609.26675/LearningObjectives.lean`)**: For OCCA ($\theta = 1/2$, $A_2 = 0$) with $n = 2$, $k = 1$, $A = I_2 \succ 0$, $D = [1, 0]^\top$, $\alpha = 1$, and $\varepsilon_0 = 1$, the vector $P_* = [-1, 0]^\top \in \mathbb{O}^{2 \times 1}$ is a global maximizer of the smoothed regularized OCCA objective on $\mathbb{O}^{2 \times 1}$, yet $(P_*^\top D)_{0,0} = -1 < 0$, so $P_* \notin \mathbb{O}_{D+}^{2 \times 1}$.
- **Amended formalization**: `isMaxOn_thetaTR_dichotomy_and_nepv`, `isMaxOn_modifiedThetaTR_dichotomy_and_nepv`, and `isMaxOn_occa_imp_mem_or_neg_mem_and_nepv` prove the sharp dichotomy: any global maximizer $P_* \in \mathbb{O}^{n \times k}$ satisfies either $P_* \in \mathbb{O}_{D+}^{n \times k}$ or $(-P_* \in \mathbb{O}_{D+}^{n \times k} \text{ and } A_2 P_* = 0)$, and in both branches $P_*$ unconditionally solves the NEPv and attains the $|k|$ largest eigenvalues of $H_{\varepsilon_0}(P_*)$.

---

### 4. $\Theta$-Trace Ratio KKT Equivalence (Subsection 6.2.1, lines 1663–1666): Symmetry of $D^\top P$ When $\psi_3(T_0(P)) = 0$

- **Source statement**: From $H_{\varepsilon_0}(P) P - \mathscr{H}_{\varepsilon_0}(P) = P (\psi_3(T_0(P)) D^\top P)$ on $\mathbb{O}^{n \times k}$, lines 1663–1666 conclude via Theorem 2.1 that $P$ solves the Stiefel KKT system if and only if $P$ solves the NEPv and $D^\top P$ is symmetric. When $\psi_3(T_0(P)) = 0$ (i.e. $\mathrm{tr}(P^\top A_2 P) + \mathrm{tr}(P^\top D) = 0$), $\psi_3(T_0(P)) D^\top P = 0$ is automatically symmetric regardless of $D^\top P$.
- **Counterexample (`thetaTR_kkt_nonsymm_counterexample` in `Papers/arxiv-2609.26675/ThetaTraceRatio.lean`)**: With $n = k = 2$, $\theta = 1/4$, $A_1 = I_2 \succ 0$, $A_2 = 0$, $D = e_0 e_1^\top$, $\alpha = 1$, $\varepsilon_0 = 1$, and $P = I_2 \in \mathbb{O}^{2 \times 2}$, we have $\psi_3(T_0(P)) = 0$, $P$ satisfies both `IsStiefelKKT` and `IsNEPvSolution`, yet $D^\top P = e_1 e_0^\top$ is not symmetric.
- **Amended formalization**: `isStiefelKKT_thetaTR_iff` establishes exact equivalence with `(thetaTRCoeff2 θ (thetaTRTraceMap A₁ A₂ D P) • (Dᵀ * P)).IsSymm`, and `isStiefelKKT_thetaTR_iff_of_ne_zero` proves symmetry of `Dᵀ * P` under `thetaTRObj θ A₁ A₂ D P ≠ 0`.

---

### 5. $\Theta$-Trace Ratio Stopping Normalization Factor $\xi$ (Subsection 6.2.1, lines 1667–1670): Missing Absolute Value on $\psi_1(x)$

- **Source statement**: Comment (1) after Theorem 3.1 (line 912) defines the general KKT residual normalization factor as $\xi = \sum_{i=1}^N |\psi_i(T_0(P))| \, \|\partial g_i(P)/\partial P\|_{\mathrm{F}} + n \alpha > 0$. In Subsection 6.2.1 (line 1669), however, the paper omits the absolute value on $\psi_1(x) = -2 \theta (x_2 + x_3)^2 / x_1^{2\theta + 1} \le 0$ and writes $\xi = \psi_1(x) \, 2 \|A_1\|_{\mathrm{F}} + \psi_2(x) \, 2 \|A_2\|_{\mathrm{F}} + \psi_3(x) \|D\|_{\mathrm{F}} + n \alpha$. Because $\psi_1(x)$ can be negative while the other terms are bounded, this formula can produce $\xi < 0$, inverting the sign of the normalized KKT residual in Eq. (3.8).
- **Counterexample (`thetaTR_xi_nonpos_counterexample` in `Papers/arxiv-2609.26675/ThetaTraceRatio.lean`)**: Taking $n = 2$, $k = 1$, $\theta = 1/2$, $A_1 = \mathrm{diag}(10, 1) \succ 0$, $A_2 = I_2 \succ 0$, $D = 0$, $\alpha = 1$, and $P = [0, 1]^\top \in \mathbb{O}_{D+}^{2 \times 1}$ (all standing hypotheses of Eq. (6.7) and Algorithm 3.1), we have $T_0(P) = [1, 1, 0]^\top \in \mathfrak{D}$, $\psi_1 = -1$, $\psi_2 = \psi_3 = 2$, $\|A_1\|_{\mathrm{F}} = \sqrt{101}$, $\|A_2\|_{\mathrm{F}} = \sqrt{2}$, and `thetaTR_xi_printed` evaluates to $4\sqrt{2} + 2 - 2\sqrt{101} < 0$.
- **Amended formalization**: `thetaTR_xi_abs` puts $|\cdot|$ around each partial derivative coefficient (`|thetaTRCoeff1 θ x| * (2 * ‖A₁‖) + |thetaTRCoeff2 θ x| * (2 * ‖A₂‖) + |thetaTRCoeff2 θ x| * ‖D‖ + n * α`), and `thetaTR_xi_abs_pos` proves `0 < thetaTR_xi_abs θ A₁ A₂ D P α` whenever `Nonempty n` and `0 < α`.

## Source & Attribution

- **Title**: *NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm Regularization*
- **Author(s)**: Ren-Cang Li, Li Wang, Lei-Hong Zhang, Zhaojun Bai
- **Copyright**: Copyright © 2026 Ren-Cang Li, Li Wang, Lei-Hong Zhang, Zhaojun Bai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26675 (`arXiv:2609.26675`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder contains a formalization in Lean 4 of Ren-Cang Li, Li Wang, Lei-Hong Zhang, and Zhaojun Bai, *NEPv Approach for Optimization on Stiefel Manifold with the $(2,1)$-norm Regularization* (`arXiv:2609.26675v1`, source file `NEPvL21rep.tex`). All definitions, theorems, lemmas, and counterexamples compile with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib`, `TauCeti`, and `PaperLib` (`Matrix.stiefelMatrixSet`, `Matrix.stiefelTangentSubspace`, `Matrix.stiefelPolarFactor`, `Matrix.rowL2Norm`, `Matrix.rowL2L1Norm`, `Matrix.Interlaces`, `Matrix.exists_orthogonal_posSemidef_mul`, `Matrix.IsHermitian.eigenvalues₀`).

Section 7 of the paper presents empirical MATLAB numerical experiments and performance tables (`Tables 7.1–7.2` and `Figures 7.1–7.6`), which are outside the scope of deductive mathematical theorems; all mathematical definitions, theorems, lemmas, algorithmic convergence and reduction identities, concrete learning objectives, and Section 8 extensions in Sections 1–6 and 8 are formalized in the modules below. Five formalization notes discovered during formalization are documented with machine-checked counterexamples and amended theorems in `## Formalization Notes`.

## Module Map (`namespace Papers.arxiv_2609_26675`)

- `Papers/arxiv-2609.26675.lean`: Root export module importing all paper modules.
- `Papers/arxiv-2609.26675/StiefelNorms.lean`: Section 1–2 foundations — Frobenius neighborhoods `stiefelNeighborhood`, positive semidefinite selector set `stiefelPosSelectorSet` and polar trace alignment/rigidity, entrywise Euclidean matrix gradients `euclideanGrad`, multivariable chain rule, trace-power gradients, first-order Stiefel KKT necessity, and Ky Fan top-$r$ eigenvalue sums `kyFanTopSum` with attainment and equality rigidity.
- `Papers/arxiv-2609.26675/SparsityEffect.lean`: Sections 3 and 5 — rank-one row projections `rowRankOne`, trace reformulation of $\|P\|_{2,1}$, $\varepsilon_0$-smoothed regularizer `smoothedRowL2L1` and Fréchet derivative, descending row-norm lower bounds (Theorem 5.1), extreme Stiefel matrices, exact and smoothed unit-interval $\ell_2$-constrained extremal characterizations (Lemma 5.1, Lemma 5.2), minimum-$(2,1)$-norm characterization (Theorem 5.2, Theorem 5.4), and $\alpha \to \infty$ accumulation-point row-sparsity theorems (Theorem 5.3, Theorem 5.5).
- `Papers/arxiv-2609.26675/NEPvCore.lean`: Sections 2 and 3 — Stiefel KKT vs. NEPv eligibility (Theorem 2.1), `NEPvAnsatz`, self-consistent-field (SCF) iterate sequences `IsSCFSequence` with existence, objective monotonicity, accumulation-point NEPv optimality, and global-maximizer optimality, atomic functions and consistent families (`IsAtomicNEPv`, `IsEqAtomicNEPv`, `IsAtomicNEPvFamily`), convex composition theorem (Theorem 2.2), and $\varepsilon_0$-smoothed $(2,1)$-regularized NEPv theorem (Theorem 3.1).
- `Papers/arxiv-2609.26675/AtomicTraces.lean`: Section 2 Table 2.1 — scalar and positive semidefinite power-trace Young inequalities (`posSemidef_trace_mul_pow_stiefel_le`, `posSemidef_trace_mul_pow_le`), atomic NEPv verification for $\mathrm{tr}((P^\top D)^m)$ and $\mathrm{tr}((P^\top A P)^m)$ on `Matrix.stiefelMatrixSet` and `stiefelPosSelectorSet`, and the sign counterexample `thm_main_NEPv_cvx_part_b_counterexample`.
- `Papers/arxiv-2609.26675/RegularizedLOCG.lean`: Sections 3, 4, and 8 — augmented convex composition reformulation (`augmentedTraceMap`, `unperturbedOuterFn`, `smoothedOuterFn`), KKT residual equivalence, smoothed SCF monotonicity/convergence, Stiefel Riemannian gradient and LOCG subspace reduction (`locgReducedObj`, `locgReducedNEPvMatrix`, `nepvAnsatz_locgReduced`, `locgInitBasis`, `locgStep_mem_stiefel_and_obj_le`), and Section 8 multi-trace $p$-power regularization ($0 < p \le 1$).
- `Papers/arxiv-2609.26675/GeneralTraceShift.lean`: Subsection 6.5 & Section 1 UMDS — general three-block trace-power family (`generalTraceMap`, `quadGeneralTraceMap`), $m_i = 2$ spectral shift $A_i \mapsto A_i + \|A_i\|_{\mathrm{F}} I_n$ (both with and without the selector block $T_3$), and uniform multidimensional scaling (`umdsShiftedOuterFn`, `smoothedRegObj_umds_nepvAnsatz`) from Eq. (1.4).
- `Papers/arxiv-2609.26675/ThetaTraceRatio.lean`: Subsection 6.2 — rank-positivity lemmas, squared $\Theta$-trace ratio (`thetaTRObj`) for $0 \le \theta \le 1/2$, convexity on `thetaTRDomain`, closed-form gradient/NEPv/LOCG formulas, unconditional maximizer dichotomy, $1/2 < \theta \le 1$ workaround (`modifiedThetaTRObj`), and Subsection 6.2.1 KKT-symmetry and $\xi$-normalization counterexamples/repairs.
- `Papers/arxiv-2609.26675/LearningObjectives.lean`: Section 3 line 912 & Subsections 6.1, 6.3, 6.4 — general $\xi$ positivity, regularized MAXBET (`maxbetObj`, KKT, LOCG, `maxbetXi`, maximizer optimality, and printed outer-function counterexample), modified LDA (`modifiedLDAObj`), regularized OCCA (`occaObj`, maximizer dichotomy, and `-P_*` counterexample), and concrete `3 × 2` joint non-vacuity witness `learningObjectives_nonvacuity_witness_fin3_fin2`.
