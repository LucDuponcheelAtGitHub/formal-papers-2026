# Positivity-Preserving Dynamical Low-Rank Methods for the Vlasov Equation

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the theoretical framework, quadratic programming equivalences, and
structure-preserving correction invariants in `arXiv:2606.31662v1`.

## Formalization Notes

1. **Sign discrepancy in the closed-form active-set step (`vlasov.tex`, Section 3.2, lines 368–373, `arXiv:2606.31662v1`)**
   - **Note**: For the standard quadratic program in Section 3.2 with $\mathbf{Q} = 2\mathbf{I}_r$ and $\mathbf{c} = \mathbf{0}$, the Lagrangian $\mathcal{L}(\mathbf{x},\boldsymbol{\lambda}) = \frac{1}{2}\mathbf{x}^\top\mathbf{Q}\mathbf{x} + \boldsymbol{\lambda}^\top(\mathbf{A}\mathbf{x}-\mathbf{y})$ (`vlasov.tex:344–346`) gives the KKT stationarity condition $\mathbf{Q}\mathbf{x} + \mathbf{A}^\top\boldsymbol{\lambda} = \mathbf{0}$ (`vlasov.tex:351`), i.e. $\mathbf{x}^\star = -\frac{1}{2}\mathbf{A}^\top\boldsymbol{\lambda}$ (`vlasov.tex:362`). Imposing the active equality constraints $\mathbf{A}_{\mathcal{S}}\mathbf{x}^\star = \mathbf{y}_{\mathcal{S}}$ yields the dual multiplier $\boldsymbol{\mu}^\star = -2(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$ (`vlasov.tex:370`), from which stationarity gives
     $$\delta\mathbf{K}^\star = -\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = \mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$$
     (which equals $-\mathbf{V}_{\mathcal{S}}^\top(\mathbf{V}_{\mathcal{S}}\mathbf{V}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$ upon substituting $\mathbf{A}_{\mathcal{S}} = -\mathbf{V}_{\mathcal{S}}$). In the printed closed-form primal-dual formula (`vlasov.tex:371`), the sign on $\delta\mathbf{K}^\star$ is printed with the opposite sign as $\delta\mathbf{K}^\star = \frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = -\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$.
   - **Counterexample**: Formalized and verified in `Papers.arxiv_2606_31662.cfpd_unrepaired_sign_counterexample` (`Papers/arxiv_2606_31662/NonVacuityWitnesses.lean`). On the rank-$1$ low-rank state $\mathbf{X} = (1)$, $\mathbf{V} = (1)$, $\widetilde{\mathbf{S}} = (-1)$ in $\mathbb{R}^{1 \times 1}$, the active row subproblem (Proposition 3.1) has $\mathbf{A}_{\mathcal{S}} = -\mathbf{V} = (-1)$ and $\mathbf{y}_{\mathcal{S}} = (-1)$, giving $\boldsymbol{\mu}^\star = (2) > \mathbf{0}$. The un-amended formula $\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = -\mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$ yields $\delta\mathbf{K}_{\mathrm{raw}} = (-1)$, which violates active equality ($\mathbf{A}_{\mathcal{S}}\delta\mathbf{K}_{\mathrm{raw}} = (1) \ne (-1) = \mathbf{y}_{\mathcal{S}}$), primal feasibility, and KKT stationarity ($2\delta\mathbf{K}_{\mathrm{raw}} + \mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = (-4) \ne \mathbf{0}$).
   - **Amended formalization**: `closedFormPrimal`, `closedFormPrimal_eq`, `closedFormPrimalDual_stationarity_and_feasible`, and `closedFormPrimalDual_isQPKKT` in `Papers/arxiv_2606_31662/PositivityCorrectionKL.lean` use $\delta\mathbf{K}^\star = -\frac{1}{2}\mathbf{A}_{\mathcal{S}}^\top\boldsymbol{\mu}^\star = \mathbf{A}_{\mathcal{S}}^\top(\mathbf{A}_{\mathcal{S}}\mathbf{A}_{\mathcal{S}}^\top)^{-1}\mathbf{y}_{\mathcal{S}}$ and prove exact active feasibility, KKT stationarity, and global primal optimality.

## Source & Attribution

- **Title**: *Positivity-preserving dynamical low-rank methods for the Vlasov equation*
- **Author(s)**: Katharina Kormann, Murtazo Nazarov, Junjie Wen
- **Copyright**: Copyright © 2026 Katharina Kormann, Murtazo Nazarov, Junjie Wen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.31662 (`arXiv:2606.31662v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers the mathematical definitions, identities, propositions, quadratic
programming reductions, algorithm invariants, and feasibility remarks in Sections 1–4 and
Section 6 of `vlasov.tex` (`arXiv:2606.31662v1`) under standard
Lean axioms:

- **Continuous & discrete low-rank Vlasov–Poisson framework (`LowRankVlasov.lean`)**:
  - Continuous Vlasov–Poisson mass conservation (`vlasovPoisson_mass_conserved`) and differential
    1D1V mass and momentum conservation identities (`hasDerivAt_vlasov_continuousMass`,
    `vlasov_continuousMass_deriv_eq_zero`, `hasDerivAt_vlasov_continuousMomentum`,
    `vlasov_continuousMomentum_deriv_eq_zero`) derived from partial derivatives of $f(t,x,v)$,
    differentiation under the integral sign, integration by parts, and the 1D Poisson equation.
  - Continuous and discrete rank-$r$ decompositions
    $f_h(x,v) = \sum_{i,j} X_i(x) S_{ij} V_j(v) = \sum_j K_j(x) V_j(v) = \sum_i X_i(x) L_i(v)$
    and $\mathbf{F} = \mathbf{X}\mathbf{S}\mathbf{V}^\top = \mathbf{K}\mathbf{V}^\top =
    \mathbf{X}\mathbf{L}^\top$, together with Frobenius norm invariance under orthonormal frames
    (`frobeniusNorm_lowRankMatrix_eq`).
  - Tangent-space orthogonal projector splitting
    $P_{\mathcal{T}_f\mathcal{M}} = P_{\mathcal{V}} - P_{\mathcal{X}\mathcal{V}} + P_{\mathcal{X}}$:
    idempotence (`tangentProjector_idempotent`), Frobenius self-adjointness
    (`frobeniusInner_tangentProjector_left`), range characterization
    (`mem_range_tangentProjector_iff`), and existence/uniqueness of gauge-fixed tangent
    decompositions (`existsUnique_gauge_tangent_decomp`).
  - Rank-adaptive SVD truncation Frobenius error identity and relative tolerance bound
    (`frobeniusNorm_svd_truncation_error_sq`, `frobeniusNorm_svd_truncation_le`).
- **Positivity-preserving `PP-KL` correction (`PositivityCorrectionKL.lean`)**:
  - Error control estimates in Section 3.1 (`positivityKL_error_bound`,
    `positivityKL_error_bound_orthonormal`) and structural equivalence between the $\mathbf{K}$- and
    $\mathbf{L}$-correction problems (`isPositivityKLOpt_iff_isPositivityLOpt`).
  - **Proposition 3.1 (Row Separability)**: equivalence between the matrix Frobenius problem
    and the $N_x$ independent row-wise vector quadratic programs in Section 3.1
    (`rowSeparability_opt_iff`), plus optimality of $\delta\mathbf{K}_i = \mathbf{0}$ on already
    nonnegative rows (`rowSeparability_zero_row_opt`).
  - KKT stationarity, span inclusion, **Proposition 3.2 (Active-Set Sparsity)**
    (`activeSet_sparsity_of_linearIndependent`), and closed-form equality-constrained primal-dual
    optimality in Section 3.2 (`closedFormPrimalDual_stationarity_and_feasible`,
    `closedFormPrimalDual_isQPKKT`).
  - Structure-preserving invariance of Algorithm 2 (Section 3.3): preservation of
    column orthonormality and entrywise nonnegativity
    (`ppklStep_preserves_positivity_and_orthonormal`).
- **Mass- and momentum-conservative `MMC-PP-S` correction (`ConservativeCorrectionS.lean`)**:
  - Discrete mass and momentum functionals (`discreteMass`, `discreteMomentum`,
    `scaledDiscreteMass`, `scaledDiscreteMomentum`).
  - **Proposition 4.1**: Kronecker vectorization identity
    $\mathrm{vec}(\mathbf{A}\mathbf{B}\mathbf{C}) = (\mathbf{C}^\top \otimes \mathbf{A})
    \mathrm{vec}(\mathbf{B})$ (`vec_mul_mul_eq_kronecker_mulVec`).
  - Exact equivalence between the matrix optimization problem and the
    vectorized Kronecker-product quadratic program in Section 4
    (`mmcpps_equiv_vectorizedQP`, `isMMCPPSOpt_iff_isQPPrimalOpt`).
  - Structure-preserving invariance of Algorithm 3 (Section 4): simultaneous
    preservation of column orthonormality, entrywise nonnegativity, discrete total mass, and
    discrete total momentum (`mmcppsStep_preserves_positivity_mass_momentum`).
- **Intended-domain non-vacuity, sharpness, and formalization note witnesses (`NonVacuityWitnesses.lean`)**:
  - Concrete non-degenerate rank-$2$ states on $4 \times 4$ phase space witnessing global KKT and
    primal optimality as well as full step transitions for both `PP-KL`
    (`exists_rank2_ppkl_opt_witness`, `exists_rank2_ppkl_step_witness`) and `MMC-PP-S`
    (`exists_rank2_mmcpps_opt_witness`, `exists_rank2_mmcpps_step_witness`), nonzero smooth $L^1$
    witnesses for 1D1V continuous mass and momentum conservation
    (`exists_vlasov_continuousMass_witness`, `exists_vlasov_continuousMomentum_witness`), a
    rank-$1$ infeasibility sharpness witness (`exists_rank1_infeasible_witness`) illustrating
    Remark 2 and Section 6, and a rank-$1$ counterexample (`cfpd_unrepaired_sign_counterexample`)
    for the sign in the closed-form active-set step (Section 3.2).

The semi-discrete Fourier/RK4 PDE discretization, asymptotic operation counts ($O(Nr^3)$ vs.
$O(r^6)$), and MATLAB numerical benchmarks in Section 5 (Landau damping,
LD-BGK, two-stream instability, and runtime measurements) are computational experiments and are not
formalized.

## Module Overview & Source Correspondence

| Source section | Module (`Papers/arxiv_2606_31662/...`) | Main declarations |
|:--- |:--- |:--- |
| Section 2 (Low-rank Vlasov–Poisson & BUG integrator, Algorithm 1) & Section 4 conservation | `LowRankVlasov.lean` | `vlasovPoisson_mass_conserved`, `hasDerivAt_vlasov_continuousMass`, `vlasov_continuousMass_deriv_eq_zero`, `hasDerivAt_vlasov_continuousMomentum`, `vlasov_continuousMomentum_deriv_eq_zero`, `evalLowRankContinuous_eq_sum_factorK`, `evalLowRankContinuous_eq_sum_factorL`, `lowRankMatrix`, `frobeniusNorm_lowRankMatrix_eq`, `tangentProjector_idempotent`, `frobeniusInner_tangentProjector_left`, `mem_range_tangentProjector_iff`, `existsUnique_gauge_tangent_decomp`, `frobeniusNorm_svd_truncation_le` |
| Section 3 (`PP-KL` scheme, Propositions 3.1–3.2, Remarks 1–2, Algorithm 2) | `PositivityCorrectionKL.lean` | `IsPositivityKLFeasible`, `IsPositivityKLOpt`, `IsPositivityLOpt`, `positivityKL_error_bound`, `positivityKL_error_bound_orthonormal`, `rowSeparability_opt_iff`, `rowSeparability_zero_row_opt`, `kkt_opt_mem_span_strictlyActive`, `activeSet_sparsity_of_linearIndependent`, `closedFormPrimalDual_stationarity_and_feasible`, `closedFormPrimalDual_isQPKKT`, `IsPPKLStep`, `ppklStep_preserves_positivity_and_orthonormal` |
| Section 4 (`MMC-PP-S` scheme, Proposition 4.1, Algorithm 3) | `ConservativeCorrectionS.lean` | `discreteMass`, `discreteMomentum`, `scaledDiscreteMass`, `scaledDiscreteMomentum`, `IsMMCPPSFeasible`, `IsMMCPPSOpt`, `vec_mul_mul_eq_kronecker_mulVec`, `mmcpps_equiv_vectorizedQP`, `isMMCPPSOpt_iff_isQPPrimalOpt`, `IsMMCPPSStep`, `mmcppsStep_preserves_positivity_mass_momentum` |
| Sections 2–4 & Section 6 (Conclusion, non-vacuity, sharpness, and closed-form step counterexample) | `NonVacuityWitnesses.lean` | `witnessFrameX_orthonormal`, `witnessFrameV_orthonormal`, `witness_uncorrected_has_negative_entry`, `exists_rank2_ppkl_opt_witness`, `exists_rank2_ppkl_step_witness`, `exists_rank2_mmcpps_opt_witness`, `exists_rank2_mmcpps_step_witness`, `exists_rank1_infeasible_witness`, `cfpd_unrepaired_sign_counterexample`, `exists_vlasov_continuousMass_witness`, `exists_vlasov_continuousMomentum_witness` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system 'Papers.arxiv_2606_31662'`
- `lake exe axioms --module 'Papers.arxiv_2606_31662'`
