# Low-Rank Approximation by Randomly Pivoted LU (`arXiv:2601.22344`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Aurèle Gilles and Heather Wilber, *"Low-Rank Approximation by Randomly Pivoted LU"* (`arXiv:2601.22344v1`). All theorems, propositions, lemmas, corollaries, algorithms, and formalization notes counterexamples are formalized inside `namespace Papers.arxiv_2601_22344` (exported by [`Papers.arxiv_2601_22344`](Papers/arxiv_2601_22344/)) using **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) alone, with zero additional axioms or megatheorems.

## Formalization Notes

The notes below record typographical and sign discrepancies identified in
Marc Aurèle Gilles and Heather Wilber, *"Low-Rank Approximation by Randomly Pivoted LU"*
(`arXiv:2601.22344v1`, [arXiv:2601.22344](https://arxiv.org/abs/2601.22344)),
referencing line numbers in `paper.tex`. All main results
of the paper hold under the corrected formulas below and are formalized unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in
`Papers/arxiv_2601_22344/`.

1. **Section 2.1 — Loewner partial order sign (`paper.tex:162`, `arXiv:2601.22344v1`)**
   - *Printed text*: Defines `A ⪯ B` to mean `A - B ⪰ 0`.
   - *Correction*: The paper's PSD matrix inequalities (`Φ(G) ⪯ G` at `paper.tex:1100` and the
     Loewner bounds at `paper.tex:358, 464, 476`) use the standard Loewner order `B - A ⪰ 0`.
   - *Counterexample*: `Papers.arxiv_2601_22344.loewner_printed_sign_counterexample`
     (`Defs.lean`) shows that for `C = (1 : Matrix (Fin 2) (Fin 2) ℂ)`,
     `C.PosSemidef` and `(C - phiMap C).PosSemidef` hold, whereas `(phiMap C - C).PosSemidef`
     fails. The formalization uses Mathlib's standard `A ≤ B ↔ (B - A).PosSemidef`.

2. **Section 2.3 — Projective CUR core formula (`paper.tex:180`, `arXiv:2601.22344v1`)**
   - *Printed text*: States the projective CUR core matrix as `U = R^{\dagger} A C^{\dagger, *}`.
   - *Correction*: The Frobenius-optimal core matching the QR-based core formula in Section 4.1
     (`paper.tex:672–674`) is `U = C^{\dagger} A R^{\dagger}`.
   - *Counterexample*: `Papers.arxiv_2601_22344.projCur_printed_formula_counterexample`
     (`LowMemoryCUR.lean`) shows on `A = Matrix.of ![![1, 2], ![3, 4]]` with
     `C = A.submatrix id ![1, 0]` and `R = A.submatrix ![0, 1] id` that `C.pinv * A * R.pinv`
     achieves `0` Frobenius error while `R.pinv * A * C.pinvᴴ` leaves strictly positive error.
     `projCurCore` and `frobNormSq_sub_projCur_le` prove optimality of `C.pinv * A * R.pinv`.

3. **Section 4.1 — Swapped transposes in selection-matrix residual (`paper.tex:550`, `arXiv:2601.22344v1`)**
   - *Printed text*: With `S_{\mathcal{H}} := I_{:,\mathcal{H}}` (`paper.tex:552`), the two-matvec
     expression is printed as `(I - A S_{J_k}^T U_k S_{I_k}) A e_i`.
   - *Correction*: The selection matrices act as `(I - A S_{J_k} U_k S_{I_k}^T) A e_i`.
   - *Counterexample*: `Papers.arxiv_2601_22344.selectionMatrix_printed_transpose_counterexample`
     (`LowMemoryCUR.lean`) exhibits `A = (1 : Matrix (Fin 3) (Fin 3) ℂ)`, `I = id`,
     `J = ![1, 2, 0]`, and `U = (A.submatrix I J)⁻¹`, where `curResidual A I J U *ᵥ Pi.single 0 1 = 0`
     while `(1 - A * (selectionMatrix J)ᵀ * U * selectionMatrix I) *ᵥ (A *ᵥ Pi.single 0 1) ≠ 0`.
     `curResidual_mulVec_single_eq_selectionMatrix` proves the corrected identity.

4. **Section 4.1 — Missing conjugation in Algorithm 2 (`paper.tex:644`, `arXiv:2601.22344v1`)**
   - *Printed text*: Writes `g ← A l` without complex conjugation on `l`.
   - *Correction*: Over `ℂ`, the row-norm update at `paper.tex:606, 646` requires
     `g ← A *ᵥ star l` (matching `g ← A l` when `A` and `l` are real).
   - *Counterexample*: `Papers.arxiv_2601_22344.alg2_unconjugated_counterexample`
     (`LowMemoryCUR.lean`) evaluates the `1 × 2` matrix `![![1, Complex.I]]` at pivot `(0, 0)`,
     where the true updated squared row norm is `0` while the unconjugated formula gives `4`.
     `alg2_cur_rowNormSq_update` proves the conjugated complex identity.

5. **Section 5.4 — Vandermonde displacement and DFT factorization (`paper.tex:1037–1041`, `arXiv:2601.22344v1`)**
   - *Printed text*: Uses `g_{j,1} = x_j^{n-1} - 1`, states `F_{jk} = \omega^{j(2k-1)}/\sqrt{n}`
     with `\Lambda = \mathrm{diag}(\omega^2, \omega^4, \ldots, \omega^{2n})` for `Q = F^* \Lambda F`,
     and states that `F^*` multiplies the Vandermonde displacement equation on the left.
   - *Correction*: `g_{j,1} = x_j^n - 1`; with the unitary DFT `Matrix.posDFTMatrix n`
     (`F_{jk} = \omega^{jk}/\sqrt{n}` and `\Lambda = \mathrm{diag}(1, \omega, \ldots, \omega^{n-1})`),
     `Q = F^* \Lambda F` holds for all `n ≥ 1`, and multiplying the Vandermonde displacement
     equation on the right by `F^*` yields `V = \mathrm{diag}(g)\, C\, \mathrm{diag}(e_n^T F^*)\, F`.
   - *Counterexample*: `Papers.arxiv_2601_22344.vandermonde_printed_typos_counterexample`
     (`CauchyStructured.lean`) witnesses the discrepancies at `n = 2`, `x = fun _ ↦ 2`.
     `vandermonde_sylvester` and `vandermonde_eq_diagonal_cauchy_diagonal_posDFTMatrix` prove
     the corrected identities.

6. **Appendix A.1 — Omitted prefactor in Case 2 Gram identity (`paper.tex:1168–1173`, `arXiv:2601.22344v1`)**
   - *Printed text*: Drops the scalar prefactor `1 / (|a_{r_1 c_1}|^2 \|P e_{c_1}\|_2^2)` when
     passing from line `1161` to lines `1168–1172`.
   - *Counterexample*: `Papers.arxiv_2601_22344.case2_pre_printed_counterexample`
     (`EckartYoung.lean`) evaluates `A = Matrix.of ![![2, 1], ![1, 2]]` at `k = 1`, pivot `(0, 0)`,
     obtaining `9 / 8` versus `9 / 4`. `case2_gram_identity` (`DoublingConvergence.lean`)
     retains the exact prefactor.

7. **Appendix A.1 — Omitted modulus in Case 2 conditional expectation (`paper.tex:1179–1180`, `arXiv:2601.22344v1`)**
   - *Printed text*: Prints `[A P_\perp]_{ic_1}^2` and `[A P]_{ic_1}^2` without modulus signs.
   - *Correction*: Over `ℂ`, the terms are squared moduli `|[A P_\perp]_{ic_1}|^2` and
     `|[A P]_{ic_1}|^2`.
   - *Counterexample*: `Papers.arxiv_2601_22344.case2_exp_unconjugated_modulus_counterexample`
     (`EckartYoung.lean`) exhibits `A = Complex.I • Matrix.of ![![2, 1], ![1, 2]]`, where
     `((A (P e₀)) 0)^2 = -9 / 4` has negative real part while `Complex.normSq ((A (P e₀)) 0) = 9 / 4`.
     `case2_cond_exp_le` (`DoublingConvergence.lean`) uses `Complex.normSq`.

8. **Appendix A.3 — Reversed inequality for minimum simplex coordinate (`paper.tex:1317`, `arXiv:2601.22344v1`)**
   - *Printed text*: States `1 - m_0 \le 1 - m_k` immediately after proving `m_k` is nondecreasing,
     before applying `1 - m_i \le 1 - m_0` at line `1322`.
   - *Counterexample*: `Papers.arxiv_2601_22344.printed_one_sub_min_ineq_counterexample`
     (`SimplexDynamics.lean`) evaluates `d = ![2, 1]` on `Fin 2` at `k = 1`, obtaining
     `1 - m_0 = 2 / 3` and `1 - m_1 = 1 / 2`. `min_normalizedIter_zero_le` and
     `osc_normalizedIter_le_pow` use the corrected bound `1 - m_k \le 1 - m_0`.

## Source & Attribution

- **Title**: *Low-Rank Approximation by Randomly Pivoted LU*
- **Author(s)**: Marc Aurèle Gilles, Heather Wilber
- **Copyright**: Copyright © 2026 Marc Aurèle Gilles, Heather Wilber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.22344 (`arXiv:2601.22344v1`); arXiv math.NA (2026-01-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` constitute an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2601_22344/Defs.lean) | §§1–2.2, §3.1, §A.1 | Partial LU updates (`rankOneUpdate`, `luStep`, `rpluFactorL`, `rpluFactorU`), `frobNormSq`, `tailFrobSq`, Ky Fan variational lower bound, `phiMap`, discrete `PMF` RPLU model (`rpluPivotPMF`, `rpluResidualPMF`, `rpluApproxPMF`), one-step expectations, Gram matrix bound (`integral_rpluStepPMF_gram_le_two_phiMap`), and Loewner sign counterexample (`loewner_printed_sign_counterexample`) |
| [`EckartYoung.lean`](Papers/arxiv_2601_22344/EckartYoung.lean) | §2.2, §A.1 | Eckart–Young–Mirsky optimality in squared Frobenius, Frobenius, and spectral `L²` operator norms, rank drop under `luStep`, and Appendix A.1 counterexamples (`case2_pre_printed_counterexample`, `case2_exp_unconjugated_modulus_counterexample`) |
| [`DoublingConvergence.lean`](Papers/arxiv_2601_22344/DoublingConvergence.lean) | §3.1, §A.1 | Theorem 3 (`integral_rpluResidualPMF_frobNormSq_le`, `4^k` error doubling), geometric singular-value decay corollaries (`ρ < 1/2`), asymptotic convergence, and `Fin 2` witness (`doubling_bound_witness_fin_two`) |
| [`SimplexDynamics.lean`](Papers/arxiv_2601_22344/SimplexDynamics.lean) | §3.3, §A.3 | Diagonal and simplex dynamical system (`diagPhiStep`, `simplexStep`, `normalizedIter`), oscillation contraction, support reduction, and line 1317 inequality counterexample (`printed_one_sub_min_ineq_counterexample`) |
| [`TraceRatio.lean`](Papers/arxiv_2601_22344/TraceRatio.lean) | §3.3, §A.3 | Spectral unitary reduction of `phiMap^[k] C`, Proposition 2 asymptotic trace ratio limit `1 - 1 / r` (`tendsto_trace_phiMap_iter_ratio`), `r ≥ 3` bound divergence, and `r ≤ 1` extinction |
| [`RPCholesky.lean`](Papers/arxiv_2601_22344/RPCholesky.lean) | §2.1, §2.3.5, §3.1 | PSD Schur-complement updates, RPCholesky `PMF` Markov model, Equation (6) expected residual `Phi(C)` (`integral_rpcholStepPMF_id`), and PSD nuclear-norm / truncated-SVD trace identities |
| [`RPCholeskyBounds.lean`](Papers/arxiv_2601_22344/RPCholeskyBounds.lean) | §2.3.5, §3.3 | Lemma 1 (`2^k` doubling, `integral_rpcholApproxPMF_trace_sub_le`), matrix Jensen chains (Equations (12)–(13)), Theorem 2 oversampled RPCholesky bound (`integral_rpcholApproxPMF_trace_sub_le_oversampled`), and `Fin 3` witness (`rpchol_bounds_witness_fin_three`) |
| [`PSDComparison.lean`](Papers/arxiv_2601_22344/PSDComparison.lean) | §3.2, §A.2 | Symmetric rank-2 SRPLU (`srpluBlock`, `srpluLeftFactor`, `srpluStep`), PSD preservation, one-step comparison against RPCholesky (`prop_srplu_vs_rpcholesky`, Proposition 1), and `Fin 2` witness (`srplu_vs_rpcholesky_witness_fin_two`) |
| [`LowMemoryCUR.lean`](Papers/arxiv_2601_22344/LowMemoryCUR.lean) | §2.3, §§4.1–4.3, §B | Projective CUR optimality (`projCurCore`, `frobNormSq_sub_projCur_le`), selection-matrix two-matvec CUR residual, bordered block-inversion update, Algorithm 2 squared row-norm downdates, `Q`-less QR core formula (`projCurCore_qr_eq_complex`, `projCurCore_qr_eq_real`), Woodbury preconditioner inverse (`inv_curPreconditioner_eq`), and three CUR/Algorithm 2 counterexamples |
| [`CauchyStructured.lean`](Papers/arxiv_2601_22344/CauchyStructured.lean) | §§5.1–5.4, §C | Cauchy-like Sylvester closure (`cauchyLike_schur_closure`), Loewner generators and AAA barycentric linearization (`aaa_barycentric_linearization_tfae`), Vandermonde-to-Cauchy-like unitary DFT factorization (`vandermonde_eq_diagonal_cauchy_diagonal_posDFTMatrix`) + typo counterexample, Barnes–Hut row-norm upper bounds, and certified rejection sampling (`cauchyRejectionSampling_certified`) |

## Scope & Source Notes

- **Canonical carriers**: Built directly on Mathlib (`Matrix`, `Matrix.PosSemidef`, `Matrix.unitaryGroup`, `Matrix.rectVandermonde`, `PMF`), TauCeti (`Matrix.Norms.Frobenius`, `Matrix.Norms.L2Operator`, `LinearMap.singularValues`, `EckartYoung`, `SchurComplement`), and PaperLib (`Matrix.truncatedSVD`, `Matrix.pinv`, `Matrix.pinvCurApprox`, `Matrix.nystromApprox`, `Matrix.schattenNorm`, `Complex.barycentricEval`, `Complex.loewnerMatrix`, `Matrix.cauchySubMatrix`, `Matrix.posDFTMatrix`).
- **Compiled figures & tables**: All ten figures in `keynote_figs/*.pdf` and Table 1 report numerical experiments, runtime/error scaling benchmarks, and qualitative pivot-distribution plots rather than mathematical definitions or proof diagrams.
- **Typographical discrepancies**: Eight minor typographical/sign discrepancies in `paper.tex` (`arXiv:2601.22344v1`) are documented alongside compiling counterexample theorems and adjusted formulations in `## Formalization Notes`.
