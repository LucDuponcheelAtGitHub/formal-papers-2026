# Formalization of `arXiv:2602.16191v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source
`SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v1`) during formalization in
Lean 4, together with machine-checked counterexamples and sharp amended formulations in
`Papers/arxiv_2602_16191/`.

---

### 1. Regularity Hypothesis $\alpha > r$ vs. $\alpha \ge 2r + 2$

- **Compiled location**: `SKS-GR-ASR_v3.tex`, Section 2,
  lines 126--137 (and Lemma 4.8 for $r = 0$, line 903).
- **Note**: Section 2 defines a Green's kernel of index $r \ge 0$ by assuming
  $\kappa_i \in C^{\alpha}(\Omega_i)$ with $\alpha > r$. However, the definition of the derivative
  bound $C_1$ (line 195), the higher-order Leibniz derivative bounds (4)--(6)
  (lines 226--251), and the convergence proofs in Sections 3--5 (Propositions 4.1 and 4.6,
  Lemmas 4.2, 4.3, 4.7, and 4.8, Theorems 2.1 and 2.2, Theorem 4.4,
  Theorem 4.9, Theorem 4.5, and Theorem 4.10) evaluate partial derivatives of $\kappa_i$ up
  to total order $2r + 2$ (furthermore, line 195 writes $0 \le j, k \le 2r + 2$, which would ask
  for mixed derivatives of total order up to $4r + 4$, whereas order $j + k \le 2r + 2$ suffices).
  For every $r \ge 0$, the condition $\alpha > r$ permits $r < \alpha < 2r + 2$, under which
  second- and higher-order partial derivatives need not exist or remain bounded on $\Omega_i$.
  Additionally, at $r = 0$, Lemma 4.8 (line 903) invokes Kulkarni--Nidhin
  Proposition 3.7 for the $O(h^4)$ rate, which genuinely requires piecewise-$C^1$ regularity of
  $\partial_{ss}\kappa_i$ beyond $C^2(\Omega_i)$: without this extra hypothesis, only $O(h^3)$
  holds in general.
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2602_16191.erratum_alpha_gt_r_insufficient` in
    `Papers/arxiv_2602_16191/ModelWitness.lean` constructs, for $r = 0$ and $\alpha = 1 > 0$,
    $\kappa_1(s, t) = \frac{2}{3}(s - t)^{3/2}$ on $\Omega_1$ and $\kappa_2(s, t) = 0$ on $\Omega_2$.
    Both pieces are $C^1$ on their respective closed triangles and satisfy $\kappa_1(s, s) =
    \kappa_2(s, s) = 0$, yet $\partial^2 \kappa_1 / \partial s^2 (s, 0) = \frac{1}{2} s^{-1/2}$ is
    unbounded as $s \downarrow 0$, so $(\kappa_1, \kappa_2)$ fails `IsGreensKernel 0`.
  - `Papers.arxiv_2602_16191.erratum_r0_c2_insufficient_for_oh4` in
    `Papers/arxiv_2602_16191/ModelWitness.lean` (via `r0Counterexample_lower_bound` in
    `Papers/arxiv_2602_16191/CollocationRates.lean` and `isGreensKernel_r0Kern` /
    `r0Kern_first_op_eq` in `Papers/arxiv_2602_16191/ModifiedCollocationR0.lean`) constructs a
    $C^2$ Green's kernel $\kappa(s, t) = 1000 - \sum_{p=0}^\infty \frac{\sin(2\pi 2^{p+1}(s+t))}
    {(p+1)^2 (2\pi 2^{p+1})^2}$ satisfying `IsGreensKernel 0` and smooth $x(t) = t$ such that on
    every dyadic mesh $n = 2^{q+1}$, $\|\mathcal{K}(I - Q_n)\mathcal{K}(I - Q_n)x\|_\infty \ge
    \frac{800 h^3}{(q+1)^2 (2\pi)^3}$, proving that no constant $C$ gives
    $\|\mathcal{K}(I - Q_n)\mathcal{K}(I - Q_n)x\|_\infty \le C h^4$ under `IsGreensKernel 0`
    alone.
- **Formalized statements**: `IsGreensKernel r κ₁ κ₂` in
  `Papers/arxiv_2602_16191/GreensKernel.lean` requires
  `ContDiffOn ℝ (2 * r + 2) κ₁ omegaLower ∧ ContDiffOn ℝ (2 * r + 2) κ₂ omegaUpper` together with
  diagonal continuity `∀ s ∈ unitIcc, κ₁ (s, s) = κ₂ (s, s)`, and `greensKernelConst` takes the
  maximum over total order $j + k \le 2r + 2$. At $r = 0$,
  `modifiedCollocation_opNorm_bounds_unconditional` and
  `modifiedCollocation_simple_eigenvalue_rates_unconditional` prove the $O(h^3)$ operator-norm and
  simple-eigenvalue/eigenvector rates under `IsGreensKernel 0` alone, while
  `modifiedCollocation_opNorm_bounds` and `modifiedCollocation_simple_eigenvalue_rates` make the
  piecewise-$C^1$ hypothesis on $\partial_{ss}\kappa_i$ explicit for the $O(h^4)$ rate.

---

### 2. Constant Factor in (4) and Omitted Mixed Diagonal Terms in Higher-Order Leibniz Identities

- **Compiled location**: `SKS-GR-ASR_v3.tex`, Section 2,
  line 226 ((4)), lines 231--238, and lines 246--251 ((5)--(6)).
- **Discrepancies**:
  1. **Missing factor of $3$ in (4)**: Using the bound
     $C_1 = \max_{j + k \le 2r+2} \max_{i=1,2} \sup_{(s,t)\in\Omega_i} |D^{(j,k)}\kappa_i(s,t)|$,
     the second-derivative identity on line 215 gives
     $|(\mathcal{K}x)''(s)| \le (2C_1 + C_1 s + C_1(1 - s))\|x\|_\infty = 3 C_1 \|x\|_\infty$,
     rather than $C_1 \|x\|_\infty$ as written in (4) for $j = 2$. (Similarly,
     (5)--(6) omit combinatorial factors depending on $r$.)
  2. **Omitted mixed $t$-partial diagonal jump terms in $(\mathcal{K}x)^{(3)}$ and
     $(\mathcal{K}x)^{(4)}$**: Writing $\Delta g(s) := g_1(s, s) - g_2(s, s)$, differentiating the
     diagonal jump term $\Delta\partial_s\kappa(s)\,x(s)$ in $(\mathcal{K}x)''(s)$ requires the
     chain rule $\frac{d}{ds}[f(s, s)] = \partial_s f(s, s) + \partial_t f(s, s)$ in addition to
     differentiating the moving integration limits. Thus, while the pure $s$-partial coefficients
     in `SKS-GR-ASR_v3.tex` lines 231 and 236--238 are indeed $2$ and $(3, 3, 1)$, the printed
     identities omit the mixed $t$-partial diagonal jump terms arising from $t = s$:
     $\Delta\partial_{st}\kappa(s)\,x(s)$ in $(\mathcal{K}x)^{(3)}$ (line 231), and
     $\big(3\,\Delta\partial_{sst}\kappa(s) + \Delta\partial_{stt}\kappa(s)\big)x(s) +
     2\,\Delta\partial_{st}\kappa(s)\,x'(s)$ in $(\mathcal{K}x)^{(4)}$ (lines 236--238).
- **Machine-checked counterexamples**:
  - `Papers.arxiv_2602_16191.erratum_eq004_constant_counterexample` in
    `Papers/arxiv_2602_16191/ModelWitness.lean` instantiates $r = 0$, $\kappa_1(s, t) = s - t$,
    $\kappa_2(s, t) = t - s$, and $x(t) = 1$, proving `greensKernelConst 0 L₁ L₂ = 1` and
    `‖x‖ = 1` while $|(\mathcal{K}x)''(1/2)| = 2 > 1$.
  - `Papers.arxiv_2602_16191.erratum_third_deriv_jump_counterexample` in
    `Papers/arxiv_2602_16191/ModelWitness.lean` instantiates $r = 1$, $\kappa_1(s, t) = st$,
    $\kappa_2(s, t) = (s^2 + t^2)/2$, and $x(t) = 1$, proving $(\mathcal{K}x)'''(1/2) = -1$
    whereas the printed formula $2(\partial_s^2 \kappa_1 - \partial_s^2 \kappa_2)(1/2, 1/2) x(1/2)$
    equals $-2$ (the missing $+1$ equals the omitted mixed diagonal jump
    $(\partial_{st}\kappa_1 - \partial_{st}\kappa_2)(1/2, 1/2) x(1/2) = 1$).
- **Formalized statement**: `abs_iteratedDerivWithin_fredholmContOp_le_three` in
  `Papers/arxiv_2602_16191/GreensRegularity.lean` establishes the sharp bound
  $\|(\mathcal{K}x)^{(j)}\|_\infty \le 3 C_1 \|x\|_\infty$ for $j \in \{0, 1, 2\}$, and
  `abs_iteratedDerivWithin_fredholmContOp_le` establishes the higher-order Leibniz
  bound (with explicit factor $2^{2k}$) for all $0 \le k \le 2r + 2$.

---

### 3. Omitted Factors $\|I - E\|$, $\|\varphi_n\|$ and Directed-Gap Order in (18)--(22)

- **Compiled location**: `SKS-GR-ASR_v3.tex`, Section 3.3,
  lines 395--416 ((18), (19), (21), (22)).
- **Discrepancies**:
  1. **Omitted projection norm factor $\|I - E\|$ and eigenvector norm**: For an oblique spectral
     projection $E$ onto $\mathcal{R}(E)$ and any $\varphi_n \in \mathcal{R}(E_n)$ (lines 395 and 410
     do not normalize $\|\varphi_n\| = 1$), $\operatorname{dist}(\varphi_n, \mathcal{R}(E)) \le
     \|\varphi_n - E\varphi_n\| \le \|I - E\| \operatorname{dist}(\varphi_n, \mathcal{R}(E))$.
     Because $E$ need not be orthogonal on $C([0, 1])$ or $L^\infty([0, 1])$, $\|I - E\|$ can
     strictly exceed $1$, so (18), (19), (21), and
     (22) require both $\|I - E\|$ and the vector norm ($\|\varphi_n\|$,
     $\|\varphi_n^S\|$, $\|\varphi_n^M\|$, or $\|\widetilde{\varphi}_n^M\|$) on the right-hand side
     (the outer $O(\|\cdots\|)$ asymptotic bounds remain valid after absorbing $\|I - E\|$).
  2. **Reversed arguments in the directed gap**: Lines 401 ((19)) and 415
     ((22)) write $\delta(\mathcal{R}(E), \mathcal{K}\mathcal{R}(E_n))$ and
     $\delta(\mathcal{R}(E), \mathcal{K}\mathcal{R}(E_n^M))$, whereas bounding
     $\operatorname{dist}(w, \mathcal{R}(E))$ for $w \in \mathcal{K}\mathcal{R}(E_n)$ (or
     $\mathcal{K}\mathcal{R}(E_n^M)$) uses the asymmetric directed gap
     $\delta(\mathcal{K}\mathcal{R}(E_n), \mathcal{R}(E))$ (resp.
     $\delta(\mathcal{K}\mathcal{R}(E_n^M), \mathcal{R}(E))$).
- **Machine-checked counterexample**:
  `Papers.arxiv_2602_16191.erratum_oblique_projection_norm_counterexample` in
  `Papers/arxiv_2602_16191/ModelWitness.lean` constructs the idempotent projection
  $E(v_0, v_1) = (v_0 + 2v_1, 0)$ on $(\mathbb{C}^2, \|\cdot\|_\infty)$ and $u = (0, 1)$,
  proving `IsIdempotentElem E`, `pointSubspaceDist u (range E) = 1`, and `‖u - E u‖ = 2 > 1`.
- **Formalized statement**: `proj_eigenvector_sub_rieszProjection_le`,
  `iterated_proj_eigenvector_sub_rieszProjection_le`, `modifiedProj_eigenvector_sub_rieszProjection_le`,
  and `iterated_modifiedProj_eigenvector_sub_rieszProjection_le` in
  `Papers/arxiv_2602_16191/BanachOsborn.lean` include the explicit factor `‖1 - E‖`, the
  eigenvector norm, and the properly oriented `directedGap` before bounding by the operator-product
  norm.

---

### 4. Second Bound of Proposition 4.1 ($r = 0$) and Operator Norm $\|\mathcal{K}(I - P_n)\|$

- **Compiled location**: `SKS-GR-ASR_v3.tex`, Section 4.1, Proposition 4.1 (lines 436--502),
  Lemma 4.2 ($r = 0$, lines 553--564), and Lemma 4.3 ($r = 0$, line 685).
- **Discrepancy**: Proposition 4.1 states the second bound
  $\|\mathcal{K}(I - P_n)x\|_\infty \le C_6 \|x\|_\infty h^2$ for general $x \in C[0, 1]$ and
  $r = 0$. In the proof (lines 491--499), the off-diagonal terms
  $\sum_{j \neq i} \langle (I - P_{n,j})\kappa_s, x \rangle_{\Delta_j}$ only yield
  $O(h)$ per sum at $r = 0$ unless $(I - P_{n,j})x$ is also estimated using $x \in C^1([0, 1])$
  (which brings in $\|x'\|_\infty$). Consequently, the $L^\infty$ operator norm
  $\|\mathcal{K}(I - P_n)\|$ is only $O(h)$ at $r = 0$ (and $O(h^2)$ for $r \ge 1$).
- **Formalized statements**:
  - `Papers.arxiv_2602_16191.exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne` in
    `Papers/arxiv_2602_16191/GalerkinBounds.lean` establishes the $O(h^2)$ bound
    $\|\mathcal{K}(I - P_n)x\|_\infty \le C_6 \|x'\|_\infty h^2$ for $x \in C^1([0, 1])$
    (all $r \ge 0$).
  - `Papers.arxiv_2602_16191.exists_fredholmLInfOp_sub_orthoProj_bound` proves the $L^\infty$
    operator-norm bound $\|\mathcal{K}(I - P_n)\| = O(h)$ at $r = 0$ and $O(h^2)$ for
    $r \ge 1$.
  - In Lemma 4.2 (`galerkin_opNorm_bounds` in `Papers/arxiv_2602_16191/GalerkinRates.lean`) at
    $r = 0$, the target vector is $y = \mathcal{K}\varphi$ with $\varphi \in \mathcal{R}(E)$,
    which satisfies $\mathcal{K}\varphi \in C^1([0, 1])$ with $\|(\mathcal{K}\varphi)'\|_\infty \le
    C_1 \|\varphi\|_\infty$ by (4); the formalization applies
    `exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne` directly to $\mathcal{K}\varphi$,
    avoiding the invalid $O(h^2)$ operator-norm step on $C[0, 1]$. Likewise, Lemma 4.3
    (`SKS-GR-ASR_v3.tex:685`) invokes the same invalid $\|\mathcal{K}(I - P_n)\| = O(h^2)$ step
    at $r = 0$, which `modifiedGalerkin_opNorm_bounds` avoids by applying the $C^1$ bound
    directly to $\mathcal{K}(I - P_n)\mathcal{K}\varphi$ (using the $O(h^2)$ bound on
    $(\mathcal{K}(I - P_n)\mathcal{K}\varphi)'$ from
    `iteratedDerivWithin_one_fredholmLInfToCont_sub_orthoProj_le`).

## Source & Attribution

- **Title**: *Projection-based approximations for eigenvalue problems of Fredholm integral operators with Green's kernels*
- **Author(s)**: Shashank K. Shukla, Gobinda Rakshit, Akshay S. Rane
- **Copyright**: Copyright © 2026 Shashank K. Shukla, Gobinda Rakshit, Akshay S. Rane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.16191 (`arXiv:2602.16191v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory formalizes the mathematical definitions, lemmas, propositions, and theorems of
Shashank K. Shukla, Gobinda Rakshit, and Akshay S. Rane, *"Projection-based approximations for
eigenvalue problems of Fredholm integral operators with Green's kernels"* (`arXiv:2602.16191v1`,
compiled source `SKS-GR-ASR_v3.tex`).

All declarations live in `namespace Papers.arxiv_2602_16191` and are proved under standard
Lean axioms with zero `sorry`s (see `## Formalization Notes` for repaired source regularity assumptions and
constant factors).

## Scope

- **Covered**: All analytical definitions, operator constructions, spectral perturbation bounds,
  superconvergence lemmas, and convergence rate theorems across Sections 2--5 of
  `arXiv:2602.16191v1`:
  - Banach-space spectral perturbation bounds (Theorem 2.1, Theorem 2.2, and
    (15)--(23));
  - Green's kernels, compact Fredholm integral operators (2) in both the $L^\infty([0, 1])$
    (`UnitLInf`, `fredholmLInfOp`) and $L^2([0, 1])$ (`UnitL2`, `fredholmL2Op`,
    `unitLInfToL2`, `unitContToL2`) settings (`SKS-GR-ASR_v3.tex`, lines 120, 140), moving-boundary
    Leibniz differentiation (4)--(6), and Riesz-subspace regularity;
  - Piecewise polynomial orthogonal projections $P_n$ ((7)--(10)) in both $L^\infty([0, 1])$
    (`orthoProjLInf`) and $L^2([0, 1])$ (`orthoProjL2`, with continuous inclusion compatibility
    `orthoProjL2_ae_eq_orthoProjLInf`, `SKS-GR-ASR_v3.tex`, lines 264--315), and equidistant
    collocation projections $Q_n$ ((11)--(12));
  - Galerkin and modified Galerkin superconvergence, eigenvalue/eigenvector convergence rates
    (Proposition 4.1, Lemma 4.2, Lemma 4.3, Theorem 4.4, and
    Theorem 4.5 at line 736), and the finite-rank dimension reduction
    $\dim \mathcal{R}(\mathcal{K}_n^M) \le 2n(2r + 1)$ (line 955);
  - Collocation and modified collocation superconvergence and eigenvalue/eigenvector convergence
    rates (Proposition 4.6, Lemma 4.7, Lemma 4.8, Theorem 4.9,
    and Theorem 4.10 at line 925; at $r = 0$, the $O(h^3)$ operator-norm and eigenvalue/eigenvector
    rates are proved unconditionally under `IsGreensKernel 0` alone, the $O(h^4)$ estimate cited
    from Kulkarni--Nidhin Proposition 3.7 uses the explicit piecewise-$C^1$ regularity hypothesis on
    $\partial_{ss}\kappa_i$, and `erratum_r0_c2_insufficient_for_oh4` /
    `r0Counterexample_lower_bound` prove that $O(h^4)$ fails under `IsGreensKernel 0` alone);
  - Section 5 model Green's kernel $\kappa(s,t) = \min(s,t)(1-\max(s,t))$ and exact leading
    simple eigenpair $(1/\pi^2, \sin(\pi \cdot))$, verifying joint non-vacuity of the hypotheses.
- **Non-theorem boundaries**: Floating-point numerical tables and convergence-order plots in
  Section 5 (Tables 1--4) are empirical computations rather than mathematical theorems and are
  outside the formal theorem scope; Section 5's analytical model kernel and exact leading eigenpair
  are formalized in `ModelWitness.lean`.
- **Formalization notes**: Mathematical discrepancies identified in the compiled LaTeX source together with
  machine-checked counterexamples and sharp amended formulations are documented in
  [Formalization Notes](#formalization-notes).

---

## Module Map

| Module | Paper Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`BanachOsborn.lean`](Papers/arxiv_2602_16191/BanachOsborn.lean) | Sec. 2 (Theorem 2.1, Theorem 2.2), Sec. 3.3 ((15)--(23)), Sec. 4.2 (line 955) | `osborn_subspaceGap_le`, `osborn_kulkarni_eigenvalue_mean_le`, `modifiedOp`, `finrank_range_modifiedOp_le`, `proj_eigenvector_sub_rieszProjection_le`, `iterated_proj_eigenvector_sub_rieszProjection_le`, `proj_eigenMean_sub_le`, `modifiedProj_eigenvector_sub_rieszProjection_le`, `iterated_modifiedProj_eigenvector_sub_rieszProjection_le`, `modifiedProj_eigenMean_sub_le` |
| [`GreensKernel.lean`](Papers/arxiv_2602_16191/GreensKernel.lean) | Sec. 2 (lines 120, 140, (2)) | `unitIcc`, `unitMeasure`, `UnitLInf`, `UnitL2`, `unitLInfToL2`, `unitContToL2`, `IsGreensKernel`, `partialDerivWithin2D`, `greensKernelConst`, `fredholmContOp`, `fredholmLInfToCont`, `fredholmLInfOp`, `fredholmL2ToCont`, `fredholmL2Op`, `isCompactOperator_fredholmLInfToCont`, `isCompactOperator_fredholmLInfOp`, `isCompactOperator_fredholmL2ToCont`, `isCompactOperator_fredholmL2Op` |
| [`GreensRegularity.lean`](Papers/arxiv_2602_16191/GreensRegularity.lean) | Sec. 2 ((4)--(6)) | `iteratedDerivWithin_one_fredholmContOp`, `iteratedDerivWithin_two_fredholmContOp`, `contDiffOn_fredholmContOp_of_contDiffOn`, `abs_iteratedDerivWithin_fredholmContOp_le`, `abs_iteratedDerivWithin_fredholmContOp_le_three`, `exists_contDiffOn_of_mem_range_rieszProjection` |
| [`PiecewisePolyProjections.lean`](Papers/arxiv_2602_16191/PiecewisePolyProjections.lean) | Sec. 3.1 (lines 264--315, (7)--(10)) | `piecewisePolySubspace`, `finrank_piecewisePolySubspace`, `orthoProjLInf`, `orthoProjLInf_idem`, `range_orthoProjLInf`, `norm_orthoProjLInf_le`, `exists_orthoProj_error_const`, `exists_orthoProjLInf_error_const`, `piecewisePolySubspaceL2`, `piecewiseLegendreL2`, `inner_piecewiseLegendreL2`, `orthoProjL2`, `orthoProjL2_idem`, `range_orthoProjL2`, `inner_sub_orthoProjL2_eq_zero`, `norm_orthoProjL2_le_one`, `orthoProjL2_ae_eq_orthoProjLInf` |
| [`PiecewiseInterpolatoryProjections.lean`](Papers/arxiv_2602_16191/PiecewiseInterpolatoryProjections.lean) | Sec. 3.2 ((11)--(12)) | `collocNode`, `interpProjFun`, `interpProjLInf`, `interpProjFun_at_collocNode`, `interpProjLInf_idem`, `range_interpProjLInf`, `norm_interpProjLInf_le`, `sub_interpProjFun_eq_nodalPoly_mul_dividedDiff`, `sub_interpProjFun_eq_nodalPoly_mul_hermiteGenocchi`, `exists_interpProj_error_const`, `exists_interpProjLInf_error_const` |
| [`GalerkinBounds.lean`](Papers/arxiv_2602_16191/GalerkinBounds.lean) | Sec. 4.1 (Proposition 4.1) | `exists_subOrthoProj_error_const_on_subInterval`, `exists_fredholmContOp_sub_orthoProj_bound_of_one_le`, `exists_fredholmContOp_sub_orthoProj_bound_of_contDiffOne`, `exists_fredholmLInfOp_sub_orthoProj_bound`, `exists_fredholmContOp_sub_orthoProj_bound` |
| [`GalerkinRegularity.lean`](Papers/arxiv_2602_16191/GalerkinRegularity.lean) | Sec. 4.1 (Lemma 4.3, $r = 0$) | `kernelDerivTerm`, `norm_integral_mul_unitLInf_le`, `contDiffOn_and_iteratedDerivWithin_fredholmLInfToCont`, `iteratedDerivWithin_one_fredholmLInfToCont_sub_orthoProj_le` |
| [`GalerkinRates.lean`](Papers/arxiv_2602_16191/GalerkinRates.lean) | Sec. 4.1 (Lemma 4.2, Lemma 4.3, Theorem 4.4, Theorem 4.5, line 955) | `galerkin_opNorm_bounds`, `modifiedGalerkin_opNorm_bounds`, `galerkin_simple_eigenvalue_rates`, `modifiedGalerkin_simple_eigenvalue_rates`, `finrank_range_modifiedGalerkin_le` |
| [`CollocationHelpers.lean`](Papers/arxiv_2602_16191/CollocationHelpers.lean) | Sec. 4.2 (Proposition 4.6, Lemma 4.8) | `normC2r2`, `exists_contDiff_extend_unitIcc`, `abs_integral_nodalPoly_mul_le`, `abs_integral_greensPiecewiseKernel_sub_interpProj_le` |
| [`CollocationBounds.lean`](Papers/arxiv_2602_16191/CollocationBounds.lean) | Sec. 4.2 (Proposition 4.6, Lemma 4.8) | `abs_fredholmContOp_sub_interpProj_le`, `norm_fredholmLInfOp_sub_interpProj_le`, `norm_fredholmLInfOp_mul_sub_interpProj_le` |
| [`CollocationR0Deriv.lean`](Papers/arxiv_2602_16191/CollocationR0Deriv.lean) | Sec. 4.2 (Lemma 4.8, $r = 0$) | `kernelDerivTerm0`, `hasDerivAt_integral_lower_on_cell`, `hasDerivAt_integral_upper_on_cell`, `contDiffOn_one_fredholmLInfToCont`, `abs_iteratedDerivWithin_one_fredholmLInfToCont_sub_interpProj_r0_le`, `norm_fredholmLInfOp_sub_interpProj_sq_r0_le_three` |
| [`ModifiedCollocationR0.lean`](Papers/arxiv_2602_16191/ModifiedCollocationR0.lean) | Sec. 4.2 (Lemma 4.8, $r = 0$, Kulkarni--Nidhin Prop. 3.7) | `norm_fredholmLInfOp_sub_interpProj_sq_r0_le_four`, `isGreensKernel_r0Kern`, `r0Kern_first_op_eq` |
| [`CollocationRates.lean`](Papers/arxiv_2602_16191/CollocationRates.lean) | Sec. 4.2 (Lemma 4.7, Lemma 4.8, Theorem 4.9, Theorem 4.10) | `collocation_opNorm_bounds`, `modifiedCollocation_opNorm_bounds_unconditional`, `modifiedCollocation_opNorm_bounds`, `collocation_simple_eigenvalue_rates`, `modifiedCollocation_simple_eigenvalue_rates_unconditional`, `modifiedCollocation_simple_eigenvalue_rates`, `r0Counterexample_lower_bound` |
| [`ModelWitness.lean`](Papers/arxiv_2602_16191/ModelWitness.lean) | Sec. 5 (Model kernel & non-vacuity) & Formalization notes | `isGreensKernel_modelKappa`, `fredholmContOp_modelEigenfun`, `fredholmLInfOp_modelEigenfun`, `finrank_range_rieszProjection_modelKappa_eq_one`, `exists_isSpectralCycle_modelEigenval`, `erratum_alpha_gt_r_insufficient`, `erratum_eq004_constant_counterexample`, `erratum_third_deriv_jump_counterexample`, `erratum_oblique_projection_norm_counterexample`, `erratum_r0_c2_insufficient_for_oh4` |
