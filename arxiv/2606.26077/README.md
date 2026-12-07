# Formalization of *Toward a Systematic Understanding and Interactive Search of Lyapunov-Style Proofs in Optimization* (`arXiv:2606.26077`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the PEP-to-Lyapunov conversion theory, all twelve recovered and newly discovered analytic Lyapunov convergence analyses, and the arbitrary-dimension tightness construction from TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien Nguyen, Bicheng Ying, and Shiqian Ma (`arXiv:2606.26077`).

## Formalization Notes

Formalization notes for the staged LaTeX source in the source archive (`arXiv:2606.26077`, publication date `2026-06-24`).

### 1. Figure 1, Step 3 — APPM/OHM local range membership (`figures/lyapunov_conversion_workflow.tex:96`)

- **Source location**: `figures/lyapunov_conversion_workflow.tex:96` (`\label{fig:lyapunov-conversion-workflow}`, Step 3, "Example outcome for APPM/OHM").
- **Source display vs. body text**:
  - Figure 1 Step 3 writes $\mathbf{x}_{k+1},\; \mathbf{y}_0 - \mathbf{x}_{k+1} \in \mathcal{R}(\mathbf{V}_k)$.
  - Meanwhile `sections/3_theory.tex:158` states the local range basis as $\{\mathbf{g}_{k+1},\; \mathbf{y}_0 - \mathbf{x}_{k+1}\} \subset \mathcal{R}(\mathbf{V}_k)$, and Step 4 of Figure 1 (`figures/lyapunov_conversion_workflow.tex:112-114`) expresses $V_k$ as a quadratic form in $\tilde{A}x_{k+1}$ and $y_0 - x_{k+1}$ (corresponding to $\mathbf{g}_{k+1}$ and $\mathbf{y}_0 - \mathbf{x}_{k+1}$).
- **Discrepancy and compiling counterexample**: Under the PEP coordinate conventions of `sections/2_background.tex:122-125` ($\mathbf{x}_0 = \mathbf{y}_0 = \mathbf{e}_1$, $\mathbf{x}_\star = \mathbf{e}_2$, $\mathbf{g}_j = \mathbf{e}_{j+2}$), every term $(\mathbf{g}_j - \mathbf{g}_{j+1})(\mathbf{x}_j - \mathbf{x}_{j+1})^\top$ in $\mathbf{V}_k$ has zero $\mathbf{e}_1$-component because $\mathbf{x}_j - \mathbf{x}_{j+1}$ cancels the $\mathbf{e}_1$ entries of $\mathbf{x}_j$ and $\mathbf{x}_{j+1}$. Consequently every vector in $\mathcal{R}(\mathbf{V}_k)$ has first coordinate $0$, whereas $(\mathbf{x}_{k+1})_0 = 1$, so $\mathbf{x}_{k+1} \notin \mathcal{R}(\mathbf{V}_k)$.
- **Formalized counterexample and repair (`Papers/arxiv_2606_26077/Witnesses.lean`)**:
  - `figure1_step3_disproof` establishes `appm3XVec 2 ∉ LinearMap.range (appm3VMat 1).mulVecLin` on the $N = 3$, $k = 1$ APPM/OHM PEP matrix tower.
  - `figure1_step3_repair` proves for $k \in \{1, 2\}$ that `appm3GVec (k + 1)` and `appm3YVec 0 - appm3XVec (k + 1)` belong to `LinearMap.range (appm3VMat k).mulVecLin`, are linearly independent, and span `LinearMap.range (appm3VMat k).mulVecLin`, matching `sections/3_theory.tex:158`.

### 2. Proof of Proposition 4 — Exponent in intermediate expansion of $V_{N-1}$ (`sections/4_existing_lyapunov_analyses.tex:320`)

- **Source location**: `sections/4_existing_lyapunov_analyses.tex:320` (proof of `\label{proposition:oc-halpern}`, lines 318–321).
- **Source display**: Assuming $\mu > 0$ ($\gamma = 1 + 2\mu > 1$, $\Gamma_N = \frac{1 - \gamma^N}{1 - \gamma}$, $\varphi_{N-1} = \frac{1 - \gamma^{2N}}{1 - \gamma^2}$), line 319 evaluates `eqn:oc-halpern-lyapunov` at $k = N - 1$ as
  $$V_{N-1} = \frac{(1-\gamma)\gamma^{-N}}{1-\gamma^N}\left(\frac{1-\gamma^{2N}}{1-\gamma}\|\tilde{A}x_N\|^2 - 2\langle \tilde{A}x_N, y_0 - x_N\rangle - 2\mu\|y_0 - x_N\|^2\right),$$
  and line 320 simplifies the right-hand side to
  $$(1 + \gamma^{-N})\|\tilde{A}x_N\|^2 - \frac{2(1-\gamma)\gamma^{-2N}}{1-\gamma^N}\langle \tilde{A}x_N, y_0 - x_N\rangle + \frac{(1-\gamma)^2 \gamma^{-2N}}{1-\gamma^N}\|y_0 - x_N\|^2.$$
- **Discrepancy and compiling counterexample**: Distributing the prefactor $\frac{(1-\gamma)\gamma^{-N}}{1-\gamma^N}$ across the last two terms yields $\gamma^{-N}$ rather than $\gamma^{-2N}$ (the factor $\gamma^{-N}$ is squared in those two denominators/numerators on line 320; dividing by $1 - \gamma^N$ also implicitly requires $\mu > 0$, i.e., $\gamma > 1$, whereas Proposition 4 itself holds for all $\mu \ge 0$). On the genuine OC-Halpern trajectory of the maximally $(1/2)$-strongly monotone operator $A(x) = \frac{1}{2}x$ on $\mathbb{R}$ ($N = 3$, $\mu = 1/2$, $\gamma = 2$, $y_0 = 1$, $x_\star = 0$), line 319 gives $V_2 = 0$, whereas line 320's expression evaluates to $\frac{7}{576} \neq 0$. (The statement of Proposition 4 and the remaining terminal step on lines 322–331 hold unchanged.)
- **Formalized counterexample and repair (`Papers/arxiv_2606_26077/Witnesses.lean`)**:
  - `ocHalpern_line320_disproof` verifies `IsMaximalMonotone A`, `IsSetStronglyMonotone (1 / 2) A`, `(0 : ℝ) ∈ zeroSet A`, `ocHalpernLyapunov A (1 / 2) 3 1 2 = 0`, and `ocHalpernLastDisplayTypo 2 3 ... = 7 / 576 ≠ 0`.
  - `ocHalpern_line320_repaired` proves for every real inner product space `H`, `0 < μ`, `1 ≤ N`, and `y₀ : H` that `ocHalpernLyapunov A μ N y₀ (N - 1) = ocHalpernLastDisplayRepaired (1 + 2 * μ) N ...` with the corrected $\gamma^{-N}$ factor.

## Source & Attribution

- **Title**: *Toward a Systematic Understanding and Interactive Search of Lyapunov-Style Proofs in Optimization*
- **Author(s)**: TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien Nguyen, Bicheng Ying, Shiqian Ma
- **Copyright**: Copyright © 2026 TaeHo Yoon, Jaewook J. Suh, Edward Duc Hien Nguyen, Bicheng Ying, Shiqian Ma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.26077 (`arXiv:2606.26077v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Source version**: Formalized from the staged LaTeX source in the source archive (`arXiv:2606.26077`, publication date `2026-06-24`).
- **Axiom profile**: All modules are verified in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Carrier generality**:
  - Smooth convex minimization (`GD`, `OGM2`, `OGM1`, `OGM-G`), proximal monotone and strongly monotone inclusions / fixed-point methods (`APPM`/`OHM`, `Dual-OHM`, `OS-PPM`/`OC-Halpern`, `PPM`, `Dual-OC-Halpern`), and smooth monotone / convex-concave minimax methods (`FEG`, `Dual-FEG`, `saddleGradOp`) are formalized over arbitrary complete real inner product spaces `H`, generalizing the paper's finite-dimensional $\mathbb{R}^d$ setting.
  - Matrix Gram-trace PEP identities and admissibility conditions (`Theory.lean`) are formalized for finite column tuples `P : Fin m → H` in any real inner product space `H`.
  - Bregman composite minimization (`BPGM`, `BGD`, `BPPM`) is formalized over finite-dimensional real inner product spaces `[FiniteDimensional ℝ E]` matching the $\mathbb{R}^d$ Legendre-kernel setting, and `BPPM` tightness (`bppm_tightness`) is formalized on `EuclideanSpace ℝ (Fin d)` for every dimension $d \ge 1$.
- **Numerical workflows**: The paper's interactive Python/`PEPFlow`/`sympy` Jupyter notebooks and numerical SDP certificate computations are not executed in Lean; instead, all mathematical definitions, admissibility criteria, Schur-complement basis completions, step-difference identities, convergence theorems, tightness lower bounds, and concrete non-degenerate 2D/`N = 3` instantiation witnesses are formally proved.
- **Formalization notes**: Two minor display discrepancies in the compiled LaTeX source (`figures/lyapunov_conversion_workflow.tex:96` and `sections/4_existing_lyapunov_analyses.tex:320`) are verified with compiling counterexamples and adjusted formulations in `Witnesses.lean` and documented in `## Formalization Notes`.

## Module Organization & Source Mapping

All declarations live in `namespace Papers.arxiv_2606_26077` and are re-exported by [`Papers/arxiv_2606_26077.lean`](Papers/arxiv_2606_26077/).

| Module | Source Sections & Labels | Key Declarations |
|:--- |:--- |:--- |
| [`Theory.lean`](Papers/arxiv_2606_26077/Theory.lean) | §2 (`section:background`), §3 (`section:theory`, `proposition:linear-algebra-of-lyapunov`, `section:characterization-of-admissibility`, `section:basis-completion`), App. A.1 (`section:minimax-optimization`), App. B (`appendix:lyapunov-proposition-proof`) | `nesterov_cocoercivity_of_convexOn_of_lipschitz`, `pepSmoothConvex_fixedStep_eq_trace`, `cayleyOp_contraction_identity`, `stronglyMonotone_ineq_iff_cayleyOp_contraction_ineq`, `cayleyInverseOp`, `isMaximalMonotone_cayleyInverseOp`, `pepMonotoneProximal_eq_trace`, `partialSumLyapunov_antitone`, `proposition_linearAlgebraOfLyapunov`, `IsAdmissibleLyapunov`, `schur_basis_completion_quad_eq`, `saddleGradOp_isMonotoneOperator`, `isSaddlePoint_iff_saddleGradOp_eq_zero`, `pepMinimax_eq_trace` |
| [`ProximalMonotone.lean`](Papers/arxiv_2606_26077/ProximalMonotone.lean) | §3.1/§3.3 (`alg:appm`, `alg:ohm`), §4.1.1 (Prop. 2), §4.1.2 (`alg:dual-ohm`, Prop. 3), §4.1.3 (`alg:oc-halpern`, Prop. 4, `eqn:oc-halpern-pep-proof`) | `appmIter_eq_ohm`, `ohmLyapunov_sub_succ`, `ohm_rate`, `ohmFixedPoint_rate`, `dualOhmLyapunov_sub_succ`, `dualOhm_rate`, `dualOhmFixedPoint_rate`, `ocHalpern_full_pep_certificate`, `ocHalpernLyapunov_sub_succ`, `ocHalpern_rate`, `ocHalpernFixedPoint_rate` |
| [`NewProximalMonotone.lean`](Papers/arxiv_2606_26077/NewProximalMonotone.lean) | §5.3 (`section:ppm`, Thm. 3, `eqn:ppm-pep-proof`), §5.4 (`section:dual-oc-halpern`, Thm. 4, `eqn:dual-oc-halpern-lambda-k-N`) | `ppm_full_pep_certificate`, `ppmLyapunov_sub_succ`, `ppm_rate`, `ppm_rate_inv`, `dualOcLambda_eq_ocHalpernLambda`, `dualOcHalpern_full_pep_certificate`, `dualOcLyapunov_sub_succ`, `dualOcHalpern_rate`, `dualOcHalpernFixedPoint_rate` |
| [`SmoothConvexAndMinimax.lean`](Papers/arxiv_2606_26077/SmoothConvexAndMinimax.lean) | §4.2.1–§4.2.2 (`section:ogm`, Prop. 5, `section:ogm-without-z`), §4.2.3 (`section:ogm-g`, Prop. 6), §4.3.1–§4.3.2 (`section:feg`, Prop. 7, `eq:feg_full_pep_certificate`, `section:dual-feg`, Prop. 8, `eq:dual_feg_full_pep_certificate`), §5.1 (`theorem:gd`), App. A.1 (`eqn:saddle-operator`) | `ogm2_z_elimination`, `ogm1_eq_ogm2`, `ogmBasisVec`, `ogm2Lyapunov_antitone`, `ogm2_convergence`, `ogm1_convergence`, `ogmGOrig_eq_ogmG`, `ogmG_convergence`, `ogmGOrig_convergence`, `gdLyapunov_antitone`, `gdLyapunov_step_eq`, `gd_convergence`, `feg_full_pep_certificate`, `feg_convergence`, `dualFeg_full_pep_certificate`, `dualFeg_convergence`, `feg_minimax_convergence`, `dualFeg_minimax_convergence` |
| [`BregmanComposite.lean`](Papers/arxiv_2606_26077/BregmanComposite.lean) | App. A.2 (`section:setting-composite-minimization-bregman`), §5.2 (`section:bpgm`, Thm. 2, Cor. 1, Cor. 2, Lemma 1), App. C (`appendix:bppm-tightness`) | `bpgm_isRelSmoothOn_iff_convexOn_aux`, `bpgm_full_pep_certificate_trace`, `bpgm_difference_identity`, `bpgm_lyapunov_of_optimality`, `bpgm_lyapunov`, `bgd_step_iff_grad_eq`, `bgd_lyapunov`, `bgd_lyapunov_of_grad_eq`, `bppm_lyapunov`, `bppm_lyapunov_of_optimality`, `bppm_lyapunov_legendreProx`, `bppm_tightness` |
| [`Witnesses.lean`](Papers/arxiv_2606_26077/Witnesses.lean) | Fig. 1 (`fig:lyapunov-conversion-workflow`), §4.1.3 (line 320), non-degenerate 2D witnesses | `nesterov_quadratic_benchmark`, `cayleyOp_strongMono_benchmark`, `schur_completion_benchmark`, `bilinear_saddle_benchmark`, `appm3_isAdmissibleLyapunov`, `figure1_step3_disproof`, `figure1_step3_repair`, `ocHalpern_line320_disproof`, `ocHalpern_line320_repaired`, `proximalMonotone_witness_dim2`, `smoothConvex_witness_dim2`, `minimax_witness_dim2`, `bpgm_nondegenerate_witness_dim2`, `bppm_tightness_witness_dim2` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2606_26077'
lake exe axioms --module 'Papers.arxiv_2606_26077'
```
