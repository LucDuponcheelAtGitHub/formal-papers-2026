# An NPDo Approach for Tensor Block-Diagonalization (`arXiv:2605.12932`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Recorded below are mathematical statements or display formulas in Ren-Cang Li, Li Wang, and Mei Yang,
*An NPDo Approach for Tensor Block-Diagonalization* (`arXiv:2605.12932v1`, dated May 9, 2026),
that fail literally under the paper's stated assumptions, together with the repaired Lean
formalizations and explicit counterexamples.

1. **Theorem 3.1 (Equation (3.8))**:
   - *Source text*: States for complex factor matrices that if
     $\mathrm{tr}(\widehat{P}_\ell^{\mathrm{H}}\mathscr{H}_\ell(P_1,\ldots,P_m)) \ge
     \mathrm{tr}(P_\ell^{\mathrm{H}}\mathscr{H}_\ell(P_1,\ldots,P_m)) + \eta_\ell$ for some
     $\eta_\ell \in \mathbb{R}$, then $f(\ldots,\widehat{P}_\ell,\ldots) \ge f(\ldots,P_\ell,\ldots) + \eta_\ell$.
   - *Mathematical discrepancy*: First, $\mathscr{H}_\ell$ in Equation (3.6) is
     half the Euclidean gradient $\nabla_{P_\ell} f = 2\mathscr{H}_\ell$ (compare
     Equation (2.4)), so the linear bound carries an extra factor of $2$ whenever
     $\eta_\ell < 0$, making the stated $+\eta_\ell$ lower bound false for $\eta_\ell < 0$ (even
     when replacing the left-hand side with $\Re\mathrm{tr}$). Second, over $\mathbb{C}$ the trace
     $\mathrm{tr}(\widehat{P}_\ell^{\mathrm{H}}\mathscr{H}_\ell)$ need not be real, so $\Re\mathrm{tr}$
     is needed for a well-typed real inequality.
   - *Formalization & counterexample*: `ptbdObj_update_ge_add_two_mul` proves
     $f(\ldots, \widehat{P}_\ell, \ldots) \ge f(\ldots, P_\ell, \ldots) + 2\eta_\ell$ from the
     $\Re\mathrm{tr}$ linear hypothesis; `ptbdObj_ansatz_counterexample_neg_eta` constructs a
     3-mode $2 \times 2 \times 2$ complex rank-1 Stiefel witness ($k_\ell = 1$, $n_\ell = 2$) with
     $\eta_0 = -2/5$ violating $f(P_{\mathrm{new}}) \ge f(P) + \eta_0$;
     `ptbdScaledGrad_trace_not_real_complex` constructs 3-mode $2 \times 2 \times 2$ unitary-column
     factors with $\Im(\mathrm{tr}((\widehat{P}'_0)^{\mathrm{H}}\mathscr{H}_0(P))) \ne 0$.

2. **Equation (3.16c)**:
   - *Source text*: Writes
     $\widetilde{f}(Y_1, \ldots, Y_m) = \sum_{\ell=1}^N \|\mathrm{BDiag}(\widetilde{B} \times_1 Y_1^{\mathrm{H}} \cdots \times_m Y_m^{\mathrm{H}})\|_{\mathrm{F}}^2$,
     multiplying the squared norm by an extraneous factor $N = \prod_{\ell=1}^m n_\ell$.
   - *Formalization & counterexample*: `ptbdObj_locgReducedTensor` proves the exact unsummed
     identity `ptbdObj (locgReducedTensor B S) b hk Y = ptbdObj B b hk (fun ℓ ↦ S ℓ * Y ℓ)`, and
     `locg_reduced_obj_sum_N_errata_counterexample` exhibits a 3-mode $2 \times 2 \times 2$ complex
     Stiefel instance with $N = 8$ where the literal sum evaluates to $8 \ne 1$.

3. **Lemma 4.1**:
   - *Source text*: States for an arbitrary metric space $\mathscr{G}$ that if $y_*$ is an isolated
     accumulation point of $\{y_i\}$ and every convergent subsequence to $y_*$ admits an infinite
     subset $\widehat{\mathbb{I}} \subseteq \mathbb{I}$ with $\mathrm{dist}(y_i, y_{i+1}) \to 0$ on
     $\widehat{\mathbb{I}}$, then the full sequence converges to $y_*$.
   - *Mathematical discrepancy*: Without an additional compactness assumption on the sequence (e.g.,
     relative compactness of $\{y_i\}$ or `ProperSpace`, which holds automatically
     on the compact product Stiefel manifold $\prod_{\ell=1}^m \mathrm{St}(k_\ell, n_\ell)$), an
     unbounded or non-relatively-compact sequence in a complete metric space can visit $\{0\}$
     infinitely often and return slowly to an unbounded/unit-sphere non-compact tail, making $0$ an
     isolated cluster point while failing to converge.
   - *Formalization & counterexample*: `Metric.tendsto_of_isIsolatedClusterPt_of_isCompact_range_subseq`
     (and `tendsto_of_isIsolatedClusterPt_of_compact_superset`) proves the amended lemma under
     compactness; `isolatedconvg_unbounded_dim_counterexample` exhibits an explicit bounded sequence
     in the Banach sequence space $\ell^\infty$ satisfying all hypotheses of Lemma 4.1
     that fails to converge to $0$.

4. **Equation (4.3) in Theorem 4.1(b)**:
   - *Source text*: Writes $\widehat{\mathscr{H}}_{*\ell}\, P_{*\ell} = P_{*\ell} \Lambda_{*\ell}$
     (with an extraneous right factor $P_{*\ell}$ on the left-hand side) alongside
     $\Lambda_{*\ell} = P_{*\ell}^{\mathrm{H}}\widehat{\mathscr{H}}_{*\ell} \succeq 0$.
   - *Mathematical discrepancy*: $\widehat{\mathscr{H}}_{*\ell} \in \mathbb{C}^{n_\ell \times k_\ell}$
     is rectangular (and even when $n_\ell = k_\ell$, multiplying on the right by $P_{*\ell}$ makes
     the equation false for non-idempotent orthonormal matrices). The polar decomposition of
     $\widehat{\mathscr{H}}_{*\ell}$ is $\widehat{\mathscr{H}}_{*\ell} = P_{*\ell} \Lambda_{*\ell}$,
     consistent with the proof of Theorem 4.1(b).
   - *Formalization & counterexample*: `altNPDo_accum_isUnitaryPolarFactor` proves
     `(ptbdScaledGrad B b hk (gsPrefixLimitTuple P_star P_hat ℓ) ℓ).IsUnitaryPolarFactor (P_star ℓ)`;
     `thm42b_extraneous_postfactor_counterexample` gives a $2 \times 2 \times 2$ 3-mode stationary
     witness ($k_\ell = n_\ell = 2$) where $\widehat{\mathscr{H}}_{*\ell} = P_{*\ell} \Lambda_{*\ell}$
     holds while $\widehat{\mathscr{H}}_{*\ell} P_{*\ell} = I_2 \ne P_{*\ell} \Lambda_{*\ell}$.

5. **Real transpose notation over $\mathbb{C}$ in Section 4.2 (Equation (4.20) and surrounding formulas)**:
   - *Source text*: Uses $[P_\ell^{(j)}]^{\mathrm{T}}$, $S_{\ell|j}^{\mathrm{T}}$, and
     $[Y_\ell^{(0)}]^{\mathrm{T}}$ (and omits $\Re$ in $\mathrm{tr}$) in complex formulas for the LOCG
     sufficient-ascent gap $\eta_{*j}$, the reduced initial gradient $\widetilde{\mathscr{H}}_\ell^{(0)}$,
     and the $\sin\Theta$ denominator bound.
   - *Mathematical discrepancy*: For complex matrices, $\mathrm{tr}(P_\ell^{\mathrm{T}} \mathscr{H}_\ell)$
     need not match the nuclear norm at complex stationary points (e.g., for $P_\ell^{(0)} = [\mathrm{i}, 0]^{\mathrm{T}}
     \in \mathrm{St}_{\mathbb{C}}(1, 2)$ with 3-mode tensor $B = e_0 \otimes e_0 \otimes e_0$,
     $P^{(0)}$ is already a global maximizer with $\mathscr{H}_\ell(P^{(0)}) = P_\ell^{(0)}$ and
     conjugate-transpose gap $0$, whereas $\Re\,\mathrm{tr}((P_0^{(0)})^{\mathrm{T}} \mathscr{H}_0(P^{(0)})) = -1$
     gives literal gap $2$, making $c \cdot 2 > 0$ impossible to achieve).
   - *Formalization & counterexample*: `accNPDoMaxGap`, `ptbdScaledGrad_locgReducedTensor_init`, and
     `re_trace_ptbdScaledGrad_locgInit` formalize the conjugate-transpose $(\cdot)^{\mathrm{H}}$ and
     $\Re\mathrm{tr}$ statements over `[RCLike 𝕜]`;
     `accNPDo_transpose_errata_counterexample_complex` proves no $c > 0$ sufficient-ascent step
     exists under the literal transpose on the 3-mode $2 \times 2 \times 2$ complex instance.

## Source & Attribution

- **Title**: *An NPDo Approach for Tensor Block-Diagonalization*
- **Author(s)**: Ren-Cang Li, Li Wang, Mei Yang
- **Copyright**: Copyright © 2026 Ren-Cang Li, Li Wang, Mei Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12932 (`arXiv:2605.12932v1`, May 9, 2026); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This repository folder contains a complete Lean 4 formalization of the mathematical definitions,
algebraic reformulations, optimality conditions, algorithms, convergence theorems, and special-case
reductions in Ren-Cang Li, Li Wang, and Mei Yang, *An NPDo Approach for Tensor
Block-Diagonalization* (`arXiv:2605.12932v1`, May 9, 2026).
All paper declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) strictly inside `namespace Papers.arxiv_2605_12932`, over an arbitrary `[RCLike 𝕜]`
scalar field (covering both `ℂ` and `ℝ`), and state all constructions on canonical shared carriers
from `Mathlib`, `TauCeti`, and `PaperLib`.

## Scope

- **Formalized scope**: Sections 1–4 of `arXiv:2605.12932v1`, including all
  definitions, identities, Remark 2.1, KKT and polar-KKT characterizations, Theorem 3.1, Algorithm 3.1,
  Theorem 3.2, Algorithm 3.2, Remark 3.1, Lemma 4.1, Theorem 4.1(a)–(e), the asymptotic residual
  discussion in Section 4.1, Possible Extension to general multi-Stiefel functions, and Theorem
  4.2(a)–(c), together with verified amended statements and counterexamples for statement
  discrepancies recorded in `## Formalization Notes`.
- **Non-theorem empirical scope**: Section 5 (MATLAB numerical timing/residual
  plots on randomly generated tensors) and Section 6 conclusions report empirical benchmarks rather
  than mathematical theorems; their theoretical convergence guarantees (`thm_accNPDo_convergence`,
  `altNPDo_tendsto_proj_residual_and_sinTheta`) are formalized.

## Module Map

### Supporting `PaperLib/` Modules

- `PaperLib/Topology/MetricSpace/IsolatedLimit.lean`: general metric-space isolated
  accumulation-point convergence lemma (`Metric.IsIsolatedClusterPt`, Moré–Sorensen Lemma 4.10)
  under compactness of the sequence closure / closed ball / `ProperSpace`, plus a counterexample on
  `ℓ^∞` showing compactness cannot be omitted.
- `PaperLib/Analysis/Matrix/UnitaryPolarExt.lean`: Stiefel manifold `Matrix.unitaryColsSet`,
  rectangular thin SVD (`Matrix.exists_thinSVD_unitaryCols_of_card_le`), unitary polar decomposition
  `Matrix.IsUnitaryPolarFactor`, trace duality `re tr(Xᴴ H) ≤ ‖H‖₁`, and polar `sin Θ`
  perturbation bounds over `[RCLike 𝕜]`.
- `PaperLib/Optimization/NonlinearProgramming/CoupledTrace.lean`: sum-of-coupled-traces
  Stiefel optimization model `Matrix.coupledTraceObj`, Euclidean gradient `Matrix.coupledTraceGrad`,
  NPDo ansatz inequality, SCF ascent step, and global maximizer polar-KKT necessity.

### Paper Formalization (`Papers/arxiv_2605_12932/`)

- `Papers/arxiv_2605_12932.lean`: top-level umbrella importing all submodules.
- [`Defs.lean`](Papers/arxiv_2605_12932/Defs.lean): tensor Frobenius norm `tensorFrobNorm`, mode-`ℓ` unfolding isometry,
  contiguous block partitions (`blockOffset`, `blockEmbed`, `colBlock`), core tensor `coreTensor`,
  block-diagonal operator `blockDiag`, PTBD objective `ptbdObj`, complementary-mode unfolding
  `complModeUnfold`, mode Gram matrices `modeGram`, scaled partial gradients `ptbdScaledGrad`, KKT /
  polar-KKT predicates (`IsPTBDKKT`, `IsPTBDPolarKKT`), Algorithm 3.1 trajectories (`IsAltNPDoSeq`),
  and coupled-trace reformulations.
- [`BlockDiagTheory.lean`](Papers/arxiv_2605_12932/BlockDiagTheory.lean): sequential mode-product reconstruction,
  Pythagorean least-squares equivalence, block-diagonal unitary gauge invariance and maximizer
  non-uniqueness, Tucker / PTSVD / rank-1 specializations, Fréchet derivative, amended Theorem 3.1
  ansatz bounds (plus counterexamples), constructive alternating NPDo sweeps (`altNPDoStep`,
  `altNPDoSeq`), Theorem 3.2 polar-KKT necessity at global maximizers, and stopping residuals
  (`kktStopResidual`, `gsStopResidual`).
- [`GaussSeidelConvergence.lean`](Papers/arxiv_2605_12932/GaussSeidelConvergence.lean): metric-space Lemma 4.1, general
  multi-Stiefel extension (`HasModeNPDoAnsatz`, `IsGenAltNPDoSeq`), Theorem 4.1(a)–(e) (monotone
  objective convergence, accumulation polar-KKT equations, prefix full-rank KKT theorem, isolated
  cluster convergence, `2m` summable `sin Θ` and projection-residual series), asymptotic residual
  convergence (Section 4.1), and a counterexample to the extraneous right postfactor in
  Equation (4.3).
- [`LOCGAcceleration.lean`](Papers/arxiv_2605_12932/LOCGAcceleration.lean): LOCG initial factor `locgInitFactor`, subspace
  basis specification `IsLOCGBasis` and constructive Gram–Schmidt existence `exists_isLOCGBasis`,
  Stiefel subspace parametrization `locg_subspace_param_iff`, reduced tensor `locgReducedTensor`
  with objective equivalence `ptbdObj_locgReducedTensor` and counterexample to Equation (3.16c),
  single-mode and sequential prefix contraction reuse identities, and reduced gradient / nuclear-norm
  / real-trace invariance at `Y₀`.
- [`LOCGConvergence.lean`](Papers/arxiv_2605_12932/LOCGConvergence.lean): trace-duality gap `accNPDoMaxGap`, reduced
  subproblem ascent `locg_exact_subproblem_step_ascent`, `HasAccNPDoSufficientAscent`, exact LOCG
  trajectories (`IsExactLOCGNPDoSeq`, `exists_accNPDo_seq`), complex transpose counterexample
  `accNPDo_transpose_errata_counterexample_complex`, and Theorem 4.2(a)–(c) convergence.
- [`Witnesses.lean`](Papers/arxiv_2605_12932/Witnesses.lean): joint intended-domain `3`-mode complex `4 × 4 × 4`
  multi-block witness (`ptbd_three_mode_complex_multiBlock_witness`).
