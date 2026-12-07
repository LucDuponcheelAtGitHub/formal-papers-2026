# On the Role of Relaxation and Acceleration in the Non-Overlapping Schwarz Alternating Method for Coupling

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, derivations, theorems, and
1D Laplace analytical study in Giulia Sambataro and Irina Tezaur, *On the role of relaxation and
acceleration in the non-overlapping Schwarz alternating method for coupling*
(`arXiv:2603.17143v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2603_17143`.

## Formalization Notes

The notes below record three mathematical discrepancies encountered while formalizing Giulia
Sambataro and Irina Tezaur, *On the role of relaxation and acceleration in the non-overlapping
Schwarz alternating method for coupling* (`arXiv:2603.17143v1`, compiled source
`elsarticle-template-num.tex`), together with the corresponding
Lean 4 counterexamples and amended formulations inside `namespace Papers.arxiv_2603_17143`.

---

### 1. Typographical Double Subtraction in Algorithm 3, Line 8

- **Compiled location**: Section 2.4.1, Algorithm 3 (line 692 of `elsarticle-template-num.tex`).
- **Printed formula**: Line 8 of Algorithm 3 writes the interface update as
  $$\mathbf{g}^{(k+1)} = (1 - \rho^{(k)}) \mathbf{g}^{(k)} + \rho^{(k)} \bigl[T(\mathbf{g}^{(k)}) - \mathbf{g}^{(k)}\bigr].$$
- **Note**: Expanding the printed expression gives
  $(1 - 2\rho^{(k)}) \mathbf{g}^{(k)} + \rho^{(k)} T(\mathbf{g}^{(k)})$, subtracting
  $\rho^{(k)} \mathbf{g}^{(k)}$ twice. Consequently, a nonzero fixed point
  $T(\mathbf{g}^\star) = \mathbf{g}^\star \ne \mathbf{0}$ is mapped to
  $(1 - \rho^{(k)}) \mathbf{g}^\star \ne \mathbf{g}^\star$ whenever $\rho^{(k)} \ne 0$ (for
  example, on the paper's 1D Laplace problem of Section 3.1 with $\bar{x} = 7/10$, where
  $T(7/10) = 7/10$ and $\rho^{(k)} = 7/10$ yields $21/100 \ne 7/10$).
- **Counterexample & intended formulation in Lean**:
  - Disproof of fixed-point preservation for the printed formula:
    `Papers.arxiv_2603_17143.alg3PrintedLine8NotFixedPt` (`Aitken.lean`).
  - Intended update matching Eq. (9) (line 639) and Eq. (11) (line 670),
    $\mathbf{g}^{(k+1)} = \mathbf{g}^{(k)} + \rho^{(k)} [T(\mathbf{g}^{(k)}) - \mathbf{g}^{(k)}]
    = (1 - \rho^{(k)}) \mathbf{g}^{(k)} + \rho^{(k)} T(\mathbf{g}^{(k)})$:
    `Papers.arxiv_2603_17143.aitkenStep`, `Papers.arxiv_2603_17143.IsAitkenScheduleSeq`, and
    `Papers.arxiv_2603_17143.aitkenScheduleSeq` (`Aitken.lean`).

---

### 2. Convergence Order in Theorem 1

- **Compiled location**: Section 2.4.2, Theorem 1 (lines 711--758 of `elsarticle-template-num.tex`).
- **Printed statement and proof step**: Theorem 1 states for $d = 1$ that if the unrelaxed Schwarz
  fixed-point iteration $g^{(k+1)} = T(g^{(k)})$ converges linearly ($p = 1$) to $g^\star$ (with
  $T$ locally $C^2$ near $g^\star$), then the single-evaluation dynamic Aitken-accelerated Schwarz
  scheme (Algorithm 3) converges quadratically ($p = 2$, defined on lines 707--710 as
  $|g^{(k+1)} - g^\star| / |g^{(k)} - g^\star|^2 \le c$ for $k \ge k_0$). In line 729 of the
  proof, the derivation introduces the additional assumption $\mathcal{E}^{(k)} = a e_k$ (exact
  linearity of the residual in the error), and in lines 746--755 applies the unrelaxed ratio
  $|e_k| / |e_{k-1}| \approx |\lambda|$ to iterates generated dynamically by Algorithm 3.
- **Note**: For a general smooth ($C^\infty$) nonlinear 1D coupled Dirichlet--Neumann
  Schwarz operator $T$ with $0 < |T'(g^\star)| < 1$ and $T''(g^\star) \ne 0$, consecutive dynamic
  secant updates satisfy the two-step bilinear error relation
  $e_{k+1} = \frac{T''(g^\star)}{2(1 - T'(g^\star))} e_k e_{k-1} + O(|e_{k-1}|^3)$ rather than
  $e_{k+1} = O(e_k^2)$. Because $|e_k| / |e_{k-1}| \to 0$ superlinearly along the accelerated
  sequence, the Q-order-2 ratio $|e_{k+1}| / |e_k|^2 \asymp |e_{k-1}| / |e_k| \to +\infty$ is
  unbounded, and the true Q-order (secant order) of Algorithm 3 is the golden ratio
  $\varphi = (1 + \sqrt{5}) / 2 \approx 1.618 < 2$.
- **Counterexample & amended theorems in Lean**:
  - Genuine coupled 1D nonlinear elliptic BVP counterexample on $[0, 2/3] \cup [2/3, 1]$
    (`nonlinearSchwarzOp`, smooth with $g^\star = 0$, $T'(0) = -1/2 \in (-1, 1)$, and
    $T''(0) = 1/5 \ne 0$) where Algorithm 3 (`nonlinearCounterexampleSeq`) converges to $0$ while
    $|g^{(k+1)}| / |g^{(k)}|^2 \to +\infty$:
    `Papers.arxiv_2603_17143.nonlinearCounterexample_fails_order_two` and
    `Papers.arxiv_2603_17143.not_hasConvOrder_two_nonlinearCounterexampleSeq` (`Aitken.lean`).
  - **Affine-residual regime** (matching line 729 of the proof, $\mathcal{E}(g) = a(g - g^\star)$):
    one-step exactness and $p = 2$ convergence in
    `Papers.arxiv_2603_17143.aitkenStep_of_affine_residual` and
    `Papers.arxiv_2603_17143.hasConvOrder_two_of_affine_residual` (`AitkenConvergence.lean`).
  - **Two-evaluation Steffensen--Aitken regime** ($s_{k+1} = \mathrm{aitkenStep}(T, s_k, T(s_k))$
    under local $C^2$ regularity and $|T'(g^\star)| < 1$): true quadratic Q-order $p = 2$ in
    `Papers.arxiv_2603_17143.exists_aitkenStep_unrelaxed_quad_bound` and
    `Papers.arxiv_2603_17143.exists_hasConvOrder_two_steffensenAitkenSeq`
    (`AitkenConvergence.lean`).
  - **General $C^2$ dynamic Algorithm 3 regime**: exact bilinear secant bound, the proof's
    two-step quadratic estimate $|e_{k+1}| \le C |e_{k-1}|^2$ (Eq. (12f)), and sharp
    golden-ratio $(1 + \sqrt{5}) / 2$ R-order and Q-order convergence in
    `Papers.arxiv_2603_17143.exists_aitkenStep_bilinear_bound`,
    `Papers.arxiv_2603_17143.exists_dynamicAitken_twoStep_and_rOrder`,
    `Papers.arxiv_2603_17143.hasConvOrder_goldenRatio_of_bilinear_sandwich`, and
    `Papers.arxiv_2603_17143.hasConvOrder_goldenRatio_nonlinearCounterexampleSeq`
    (`AitkenConvergence.lean`).

---

### 3. Collinear vs. Orthogonal Residuals in Theorem 2 and Remark 8

- **Compiled location**: Section 2.4.5, Theorem 2 (lines 886--925) and Remark 8 (lines 927--930
  of `elsarticle-template-num.tex`).
- **Printed statement and proof step**: For $d = 1$ and a linear fixed-point operator $T$ with
  spectral radius $|\ell_{\max}| = \max \{|\lambda| : \lambda \in \sigma(T)\}$, Theorem 2 and
  Remark 8 state that the constrained Anderson least-squares problem Eq. (13) yields the positive
  geometric distribution
  $$\alpha_j = \frac{|\ell_{\max}|^j}{\sum_{i=0}^{m_k} |\ell_{\max}|^i}, \qquad j = 0, \dots, m_k,$$
  by replacing $\|\mathbf{F}_k \boldsymbol{\alpha}\|_2^2$ in line 913 with the diagonal weighted
  variance sum $\mathcal{J}_{\mathrm{and}}(\boldsymbol{\alpha}) = \sum_{j=0}^{m_k} |\ell_{\max}|^{-j} \alpha_j^2$
  (Eq. (18b)).
- **Note**: In the scalar setting $d = 1$, a linear operator $T : \mathbb{R} \to \mathbb{R}$
  is scalar multiplication $T(g) = \lambda g$, so all residuals $f_i = (\lambda - 1) g^{(i)}$ lie
  in the same one-dimensional space and are collinear rather than pairwise orthogonal. Hence
  $\|\mathbf{F}_k \boldsymbol{\alpha}\|_2^2 = (\sum_{j=0}^{m_k} f_{k - m_k + j} \alpha_j)^2$
  contains all cross terms $2 \alpha_i \alpha_j f_{k - m_k + i} f_{k - m_k + j}$ rather than
  reducing to Eq. (18b). In particular, for $T(g) = \frac{1}{2} g$
  ($\sigma(T) = \{1/2\}$, $|\ell_{\max}| = 1/2$) along the Picard trajectory $g^{(k)} = 2^{1-k}$
  at depth $m_k = 1$, the unique chronological minimizer at every step $k \ge 1$ is
  $(\alpha_0, \alpha_1) = (-1, 2)$ (or $(2, -1)$ in reverse-chronological indexing), which has a
  strictly negative component and achieves zero combined residual rather than approaching the
  geometric weights $(2/3, 1/3)$.
- **Counterexample & amended theorems in Lean** (`AndersonSpectral.lean`):
  - Scalar continuous linear counterexample (`T = (1/2) • id` on $\mathbb{R}$ with
    `spectrum ℝ scalarHalfOp = {1 / 2}` and `IsGreatest (abs '' spectrum ℝ scalarHalfOp) (1 / 2)`):
    `Papers.arxiv_2603_17143.scalarLinearNotGeometricMinimizer`.
  - **Exact scalar linear depth-1 characterization & sign dichotomy**: for $T(g) = \lambda g$ with
    $\lambda \notin \{0, 1\}$, the unique chronological `IsAndersonMinimizer` is
    $(-\lambda / (1 - \lambda), 1 / (1 - \lambda))$ (reaching the fixed point $0$ in one step),
    whose entries are both strictly positive if and only if $\lambda < 0$, while for $0 < \lambda < 1$
    the simplex-constrained minimizer (`IsSimplexAndersonMinimizer`) is $(0, 1)$:
    `Papers.arxiv_2603_17143.isAndersonMinimizer_scalarLinear_fin_two_iff`,
    `Papers.arxiv_2603_17143.andersonStep_scalarLinear_fin_two_one`,
    `Papers.arxiv_2603_17143.scalarLinear_weights_pos_iff`, and
    `Papers.arxiv_2603_17143.isSimplexAndersonMinimizer_scalarLinear_fin_two_iff`.
  - **Weighted variance & orthogonal-residual / spectral realization**: exact completion-of-squares
    uniqueness of `andersonGeometricWeight r m` for Eq. (18b) (and its
    uniform reduction $1 / (m + 1)$ at $r = 1$), equivalence with `IsAndersonMinimizer` and
    `IsSimplexAndersonMinimizer` on any real inner product space when residuals are pairwise
    orthogonal with $\|w_j\|^2 = c r^{-j}$, and explicit continuous linear operator realization on
    `EuclideanSpace ℝ (Fin (m + 3))` with `spectrum ℝ T = {0, r}`,
    `IsGreatest (abs '' spectrum ℝ T) r`, and a Picard trajectory whose residual window uniquely
    realizes `andersonGeometricWeight r m`:
    `Papers.arxiv_2603_17143.isLeast_andersonWeightedVarObj`,
    `Papers.arxiv_2603_17143.andersonWeightedVarObj_le_min_iff`,
    `Papers.arxiv_2603_17143.andersonGeometricWeight_one`,
    `Papers.arxiv_2603_17143.isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight`, and
    `Papers.arxiv_2603_17143.exists_linearOp_spectrum_and_geometricMinimizer`.

## Source & Attribution

- **Title**: *On the role of relaxation and acceleration in the non-overlapping Schwarz alternating method for coupling*
- **Author(s)**: Giulia Sambataro, Irina Tezaur
- **Copyright**: Copyright © 2026 Giulia Sambataro, Irina Tezaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.17143 (`arXiv:2603.17143v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic footprint**: All declarations in `Papers/arxiv-2603.17143/` compile under standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no
  unproved conjecture or preprint hypotheses.
- **Canonical carriers**: Elliptic Dirichlet-to-Neumann and Neumann-to-Dirichlet operators are
  built on coercive bilinear forms on real Hilbert spaces
  (`PaperLib.Analysis.EllipticBoundarySystems.DirichletNeumann`), classical relaxation on
  Krasnoselskii averaging (`PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`), and Anderson
  acceleration on inner-product forms, unconstrained difference coordinates, and simplex mixing
  (`PaperLib.Analysis.FixedPoint.{Defs,Basic,DifferenceCoordinates,SimplexMixing}`).
- **Numerical benchmark boundary**: Section 2.1--2.4, Section 3.1 (including Theorem 3 and the
  analytical relaxation, Aitken, Anderson, and finite-difference analyses for the 1D Laplace model
  problem), and Appendix A are formalized. Section 3.2 reports finite-element numerical benchmark
  experiments (`MATLAB` / `Norma.jl` iteration counts, CPU timings, and error plots) for 2D
  neo-Hookean elasticity without mathematical theorem, proposition, lemma, or corollary statements,
  and is outside the theorem scope.
- **Statement clarifications**: Three statement discrepancies identified during formalization
  (in Algorithm 3 line 8, Theorem 1, and Theorem 2 / Remark 8) are documented in
  `## Formalization Notes` together with compiling counterexamples on genuine carriers and complete
  amended theorems.

## Module Structure

| Module | Paper sections | Summary of formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv-2603.17143/Defs.lean` | Sections 2.1--2.3 | Non-conforming and conforming DtN/NtD Schwarz interface operators (`schwarzInterfaceOp`, `conformingSchwarzOp`), coercive elliptic variational realization (`ellipticSchwarzOp`, `isFixedPt_ellipticSchwarzOp_iff_coupled_variational`), classical Krasnoselskii relaxation and trajectory equivalence (`relaxedSchwarzOp`, `alg1_trajectory_iff_alg2_trajectory`), interface stopping criteria (`interfaceAbsError`, `interfaceRelError`), and Remark 3 additive Schwarz augmented operator (`additiveSchwarzAugOp`). |
| `Papers/arxiv-2603.17143/Aitken.lean` | Section 2.4.1, Section 2.4.2 (counterexample), Appendix A | Interface jump (`interfaceJump`), vector Aitken least-squares functional and closed-form minimizer (`aitkenSecantObj`, `aitkenVecParam`, `aitkenParam`, `isLeast_aitkenSecantObj`), Aitken update and augmented two-step operator (`aitkenStep`, `aitkenAugOp`), Remark 5 safeguards (`aitkenClampedRho`, `exists_aitkenParam_outside_Icc`), Algorithm 3 schedule (`aitkenScheduleSeq`, `alg3PrintedLine8NotFixedPt`), Q-order convergence (`HasConvOrder`), and the coupled 1D nonlinear elliptic BVP counterexample to $p = 2$ for Algorithm 3 (`nonlinearSchwarzOp`, `not_hasConvOrder_two_nonlinearCounterexampleSeq`). |
| `Papers/arxiv-2603.17143/AitkenConvergence.lean` | Section 2.4.2 (Theorem 1 repairs) | Affine-residual one-step exactness and $p = 2$ convergence (`aitkenStep_of_affine_residual`, `hasConvOrder_two_of_affine_residual`), quadratic convergence of two-evaluation Steffensen--Aitken iteration (`steffensenAitkenSeq`, `exists_hasConvOrder_two_steffensenAitkenSeq`), and general $C^2$ bilinear error bounds, two-step quadratic bound $\|e_{k+1}\| \le C \|e_{k-1}\|^2$, and sharp golden-ratio $(1 + \sqrt{5}) / 2$ R-order and Q-order convergence for dynamic Aitken acceleration (`exists_dynamicAitken_twoStep_and_rOrder`, `hasConvOrder_goldenRatio_of_bilinear_sandwich`, `hasConvOrder_goldenRatio_nonlinearCounterexampleSeq`). |
| `Papers/arxiv-2603.17143/Anderson.lean` | Sections 2.4.3, 2.4.4, 2.4.6 | Chronological sliding window and coordinate least-squares bridges for Algorithm 4 (`chronologicalWindow`, `alg4_chronological_iff_isAndersonTrajectory`), exact 1D equivalence and 2D divergence between depth-1 Anderson and Aitken updates (`andersonStep_real_fin_two_eq_aitkenStep`, `exists_andersonStep_fin_two_ne_aitkenStep_plane`), unconstrained residual-difference formulation, Type-II Broyden multi-secant operator (`andersonMultiSecantOp`, `andersonMultiSecantOp_apply_diff`, `sub_andersonMultiSecantOp_eq_andersonStep`), and relative-error adaptive memory (`andersonAdaptiveMemory`, `IsAdaptiveAndersonTrajectory`). |
| `Papers/arxiv-2603.17143/AndersonSpectral.lean` | Section 2.4.5 (Theorem 2, Remark 8) | Weighted variance functional and geometric distribution (`andersonWeightedVarObj`, `andersonGeometricWeight`, `isLeast_andersonWeightedVarObj`), $d = 1$ continuous linear counterexample (`scalarHalfOp`, `scalarLinearNotGeometricMinimizer`), exact scalar linear depth-1 formula and sign dichotomy (`isAndersonMinimizer_scalarLinear_fin_two_iff`, `scalarLinear_weights_pos_iff`, `isSimplexAndersonMinimizer_scalarLinear_fin_two_iff`), and orthogonal-residual / continuous-linear spectral realization (`isAndersonMinimizer_orthogonal_iff_eq_andersonGeometricWeight`, `exists_linearOp_spectrum_and_geometricMinimizer`). |
| `Papers/arxiv-2603.17143/Laplace1DSubproblems.lean` | Section 3.1 (Part 1) | Global and coupled subdomain 1D Laplace BVPs on $[0, 1]$ split at $\bar{x} \in (0, 1)$ (`IsLaplace1DGlobalSol`, `IsLaplace1DDirichletSubSol`, `IsLaplace1DNeumannSubSol`), closed-form DtN/NtD and Schwarz maps (`laplace1DDtN`, `laplace1DNtD`, `laplace1DOp`, `laplace1DJump`), global solution recovery (`isLaplace1DGlobalSol_piecewise_of_subSol_at_xBar`), and uniform finite-difference consistency (`IsDiscreteHarmonic1D`, `discreteNeumannTrace_eq_laplace1DOp`). |
| `Papers/arxiv-2603.17143/Laplace1DAcceleration.lean` | Section 3.1 (Part 2, Theorem 3) | Theorem 3 optimal Aitken parameter $\rho^{(k)} = \bar{x}$ and 3-iteration convergence (`aitkenParam_laplace1DOp_eq_xBar`, `aitkenScheduleSeq_laplace1DOp_exact`), classical relaxation rate $\lambda(\rho) = \lvert 1 - \rho / \bar{x} \rvert$ with necessary and sufficient convergence range $0 < \rho < 2\bar{x}$ and unrelaxed ($\rho = 1$) dichotomy at $\bar{x} = 1/2$ (`tendsto_iterate_krasnoselskiiAvg_laplace1DOp_iff`, `not_tendsto_iterate_laplace1DOp_of_lt_half`), and depth-1 Anderson one-step exactness, post-convergence weights $[0, 1]^T$, and trajectory (`andersonStep_laplace1DOp_eq_xBar`, `isAndersonMinimizer_laplace1DJump_postConv_iff`, `isAndersonTrajectory_laplace1DOp`). |

## Verification

Build and check the complete formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2603_17143'
```
