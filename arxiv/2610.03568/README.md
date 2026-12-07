# A Hardy-Space Operator Acting on $\zeta$-Zeros (`arXiv:2610.03568v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Hardy-space operator acting on $\zeta$-zeros*
- **Author(s)**: Juan Manzur, Waleed Noor
- **Copyright**: Copyright © 2026 Juan Manzur, Waleed Noor (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.03568 (`arXiv:2610.03568v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a Lean 4 formalization of Juan Manzur and Waleed Noor's paper *"A Hardy-space operator acting on $\zeta$-zeros"* (`arXiv:2610.03568v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on the canonical Hardy space `TauCeti.HardySpace` ($H^2(\mathbb{D})$), reusing the upstream shift `TauCeti.hardyShift` (`PaperLib.Analysis.Complex.HardySpace.Beurling`), the dilation-averaging semigroup `PaperLib.HardySpace.noorOp` (`PaperLib.NumberTheory.RiemannZeta.NymanBeurling.Basic`), and the Nyman–Beurling functions `PaperLib.HardySpace.noorLog` and subspace `PaperLib.HardySpace.noorSpan` (`PaperLib.NumberTheory.RiemannZeta.NymanBeurling.NoorLog`).

The paper constructs a one-parameter group $(T_\tau)_{\tau \in \mathbb{R}}$ of bounded invertible operators on $H^2(\mathbb{D})$ whose adjoints shift the $\zeta$-function Riesz kernels $k_s$ vertically along imaginary lines ($T_\tau^* k_s = \frac{\bar{s} + i\tau}{\bar{s}} k_{s - i\tau}$), and deduces an invariant-subspace reformulation of the Riemann Hypothesis: for every $\tau \in \mathbb{R} \setminus \{0\}$, the Riemann Hypothesis holds if and only if the closed Nyman–Beurling subspace $\overline{\mathcal{N}}$ is $T_\tau$-invariant (and equivalently if and only if $T_\tau h_k \in \overline{\mathcal{N}}$ for at least one integer $k \ge 2$). A sign discrepancy in the Section 6 dilation-intertwining claim (`main.tex:315-318`, where $+i\tau$ should be $-i\tau$) is refuted by formal counterexamples and sharply repaired in [`InvariantSubspaceCriterion.lean`](Papers/arxiv_2610_03568/InvariantSubspaceCriterion.lean) and [Formalization Notes](#formalization-notes).

## Module Map

| Module | Paper Section(s) | Main Declarations |
| :--- | :--- | :--- |
| [`NymanBeurlingKernels.lean`](Papers/arxiv_2610_03568/NymanBeurlingKernels.lean) | Section 1 (Eqs. (B)–(D)) | `diskFunction_noorLog_geomSum`, `zetaKernel` ($k_s$), `zetaFunctional`, `inner_zetaKernel_noorLog`, `zetaFunctional_noorLog`, `zetaKernel_mem_orthogonal_iff` (with `PaperLib.HardySpace.{noorLog,noorSpan}`) |
| [`CopsonAndDiagonal.lean`](Papers/arxiv_2610_03568/CopsonAndDiagonal.lean) | Sections 2–3 (Lemma 3.1; Eqs. (1)–(9)) | `diagPhaseOp` ($D_\tau$), `copsonOp` ($\mathcal{C}$), `cesaroOp` ($\mathcal{C}^*$), `norm_copsonOp_le`, `diagDiffOp` ($Q_\tau$), `norm_cpow_add_one_sub_cpow_le`, `norm_diagDiffOp_le` |
| [`ZetaShiftOperator.lean`](Papers/arxiv_2610_03568/ZetaShiftOperator.lean) | Sections 3–4 (Props. 3.2, 3.4, 4.1; Cor. 3.3; Eqs. (7), (10)–(20)) | `zetaShiftOp` ($T_\tau$), `norm_zetaShiftOp_le`, `diffShiftOp` ($\Delta = I - S^*$), `diffShiftOp_comp_zetaShiftOp`, `zetaShiftOp_comp`, `zetaShiftEquiv`, `hardyBasis_repr_adjoint_zetaShiftOp_zero`, `hardyBasis_repr_adjoint_zetaShiftOp_succ`, `adjoint_zetaShiftOp_zetaKernel` |
| [`NymanBeurlingModel.lean`](Papers/arxiv_2610_03568/NymanBeurlingModel.lean) | Section 1 (Eq. (A)) | `hardyToUnitL2ₗᵢ` ($H^2(\mathbb{D}) \simeq L^2((0, 1])$ step-function isometry), `nbElem` |
| [`NymanBeurlingMellin.lean`](Papers/arxiv_2610_03568/NymanBeurlingMellin.lean) | Section 1 (Eq. (A)) | `embedUnitL2`, `mellin_indicator_Ioc_nbFn`, `mellin_indicator_Ioc_neg_one`, `memLp_zetaDivId` |
| [`ZetaGrowthUnderRH.lean`](Papers/arxiv_2610_03568/ZetaGrowthUnderRH.lean) | Section 1 (Eq. (A)) | `differentiableOn_invZeta`, `exists_norm_invZeta_subpoly`, `norm_zetaEntireCompletion_le_of_riemannHypothesis`, `exists_norm_riemannZeta_div_shift_le_of_riemannHypothesis` |
| [`DirichletApproxInvZeta.lean`](Papers/arxiv_2610_03568/DirichletApproxInvZeta.lean) | Section 1 (Eq. (A)) | `exists_dirichlet_approx_invZeta` |
| [`NymanBeurlingDensity.lean`](Papers/arxiv_2610_03568/NymanBeurlingDensity.lean) | Section 1 (Eq. (A)) | `noorSpan_closure_eq_top_of_riemannHypothesis`, `riemannHypothesis_iff_noorSpan_closure_eq_top` (using `PaperLib.HardySpace.riemannHypothesis_of_noorSpan_topologicalClosure_eq_top`) |
| [`InvariantSubspaceCriterion.lean`](Papers/arxiv_2610_03568/InvariantSubspaceCriterion.lean) | Sections 5–6 (Thm. 5.1; Eqs. (21)–(22)) | `inner_zetaKernel_zetaShiftOp_noorLog`, `infDist_zetaShiftOp_noorLog_ge`, `riemannHypothesis_iff_exists_zetaShiftOp_mem`, `riemannHypothesis_iff_invariant_noorSpan_closure`, `diskFunction_noorOp_geomSum`, `adjoint_noorOp_zetaKernel`, `adjoint_noorOp_comp_adjoint_zetaShiftOp`, `noorOp_comp_zetaShiftOp`, `zetaShiftOp_comp_noorOp`, `adjoint_noorOp_comp_adjoint_of_maps_zetaKernel`, `nonempty_zetaKernel_shift_pair`, `not_intertwine_pos_sign_of_maps_zetaKernel`, `not_intertwine_pos_sign_zetaShiftOp`, `not_forall_intertwine_pos_sign`, `hardyBasis_matrix_zetaShiftOp` |

## Scope

- Every compiled definition, lemma, proposition, theorem, and corollary in `arXiv:2610.03568v1` (Sections 1–6) is formalized in `namespace Papers.arxiv_2610_03568` on canonical `TauCeti` / `PaperLib` Hardy-space and Nyman–Beurling carriers, with the Section 6 intertwining sign discrepancy (`main.tex:315-318`) refuted and sharply repaired as documented in [Formalization Notes](#formalization-notes).
- Zero-density input (`RiemannZeta.not_forall_riemannZeta_sub_mul_I_eq_zero`) is formalized unconditionally in `PaperLib.NumberTheory.Analytic.{MollifiedZetaDetection,CarlsonTypeII,InghamZeroDensity}`.
- All declarations depend exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Sign discrepancy in the Section 6 dilation-intertwining relation (`main.tex:315-318`)

- **Source statement**: In Section 6 (`main.tex:315-318`, `arXiv:2610.03568v1`), after recalling $W_n^* k_s = n^{1 - \bar{s}} k_s$ ($n \ge 1$, $\mathrm{Re}\,s > 1/2$), the paper states that any bounded operator $T$ on $H^2(\mathbb{D})$ whose adjoint $T^*$ maps each $k_s$ ($\mathrm{Re}\,s > 1/2$) to a scalar multiple of $k_{s - i\tau}$ ($\tau \in \mathbb{R}$) must satisfy
  $$W_n^* T^* = n^{i\tau} T^* W_n^* \implies W_n T = n^{i\tau} T W_n.$$
- **Statement discrepancy**: For real $\tau \in \mathbb{R}$, complex conjugation gives $\overline{s - i\tau} = \bar{s} + i\tau$, and hence
  $$W_n^* k_{s - i\tau} = n^{1 - (\bar{s} + i\tau)} k_{s - i\tau} = n^{-i\tau}\, n^{1 - \bar{s}} k_{s - i\tau}.$$
  Consequently, $W_n^* T^* k_s = n^{-i\tau} T^* W_n^* k_s$, which yields the opposite exponent $-i\tau$:
  $$W_n^* T^* = n^{-i\tau} T^* W_n^* \iff W_n T = n^{-i\tau} T W_n \iff T W_n = n^{i\tau} W_n T.$$
- **Formalization in `Papers/arxiv_2610_03568/InvariantSubspaceCriterion.lean` (under standard Lean axioms)**:
  - **Non-vacuity**: `Papers.arxiv_2610_03568.nonempty_zetaKernel_shift_pair` verifies that `zetaShiftOp τ` satisfies $T_\tau^* k_s = c(s) k_{s - i\tau}$ with $c(s) = (\bar{s} + i\tau)/\bar{s} \ne 0$ for all $\mathrm{Re}\,s > 1/2$.
  - **Counterexamples**: at $n = 2$ and $\tau = \pi / (2 \log 2)$ (where $2^{i\tau} = i \ne -i = 2^{-i\tau}$), `Papers.arxiv_2610_03568.not_intertwine_pos_sign_of_maps_zetaKernel` (for any operator $T$ with $T^* k_s = c(s) k_{s - i\tau}$ and $c(s) \ne 0$ at some $\mathrm{Re}\,s > 1/2$), `Papers.arxiv_2610_03568.not_intertwine_pos_sign_zetaShiftOp`, and `Papers.arxiv_2610_03568.not_forall_intertwine_pos_sign` refute both $W_2^* T^* = 2^{i\tau} T^* W_2^*$ and $W_2 T = 2^{i\tau} T W_2$.
  - **Sharp repair**: `Papers.arxiv_2610_03568.adjoint_noorOp_comp_adjoint_of_maps_zetaKernel`, `Papers.arxiv_2610_03568.noorOp_comp_of_maps_zetaKernel`, `Papers.arxiv_2610_03568.comp_noorOp_of_maps_zetaKernel`, `Papers.arxiv_2610_03568.adjoint_noorOp_comp_adjoint_zetaShiftOp`, `Papers.arxiv_2610_03568.noorOp_comp_zetaShiftOp`, and `Papers.arxiv_2610_03568.zetaShiftOp_comp_noorOp` establish the sharp $-i\tau$ intertwining relations ($W_n^* T^* = n^{-i\tau} T^* W_n^*$, $W_n T = n^{-i\tau} T W_n$, and $T W_n = n^{i\tau} W_n T$) for `PaperLib.HardySpace.noorOp n`.
- **Effect on remaining sections**: None. The explicit upper-triangular matrix entries of $T_\tau$ (`main.tex:322`, `Papers.arxiv_2610_03568.hardyBasis_matrix_zetaShiftOp`) and all results in Sections 1–5 are unaffected.
