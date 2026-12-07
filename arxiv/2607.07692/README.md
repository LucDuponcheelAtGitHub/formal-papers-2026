# Truncated Baker--Campbell--Hausdorff and Zassenhaus Error Bounds (`arXiv:2607.07692v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of A. Arnal, F. Casas, and J. L. Ruiz-Benito, *"Error bounds for the
truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary problems"*
(`arXiv:2607.07692v1`).

## Source & Attribution

- **Title**: *Error bounds for the truncated Baker--Campbell--Hausdorff and Zassenhaus formulas in unitary problems*
- **Author(s)**: A. Arnal, F. Casas, J. L. Ruiz-Benito
- **Copyright**: Copyright © 2026 A. Arnal, F. Casas, J. L. Ruiz-Benito (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.07692 (`arXiv:2607.07692v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, lemma, corollary, and algorithm in `BBCHZ.tex`
(`arXiv:2607.07692v1`) is formalized in full generality for skew-adjoint elements of a complete
real C⋆-algebra `{𝒜 : Type*} [NormedRing 𝒜] [StarRing 𝒜] [CStarRing 𝒜] [NormedAlgebra ℝ 𝒜]
[CompleteSpace 𝒜]` (covering finite-dimensional complex matrix algebras with the `L²` operator
norm and bounded operators on complex Hilbert spaces), with zero `sorry`s.

## Scope Notes

Non-theorem numerical experiments in Section 3 (Monte Carlo trials on `20 × 20` random skew-adjoint
matrices, Figures 1–2) and references to external symbolic tables hosted on the authors' website
(`m = 4`, `p = 3`, higher-order expansions) are empirical plots/software outputs rather than
mathematical theorems; the analytical error bounds evaluated in Section 3 (`B_1^{[2]}`, `B_2^{[2]}`,
`B_1^{[3]}`, `B_2^{[3]}`) and concrete matrix / Hilbert-space operator instantiations are proved in
[`BCHExplicitBounds.lean`](Papers/arxiv_2607_07692/BCHExplicitBounds.lean) and
[`ConcreteInstantiations.lean`](Papers/arxiv_2607_07692/ConcreteInstantiations.lean). Minor typographical, index-cutoff,
and sign discrepancies in the compiled preprint (`arXiv:2607.07692v1`) are documented collegially
under `## Formalization Notes` below, with concrete matrix counterexamples and proved repairs.

## Formalization Notes

All line numbers and theorem/equation references below refer to `BBCHZ.tex`
(`arXiv:2607.07692v1`). Every mathematical discrepancy is paired with a compiling standard-Lean-axioms
counterexample on explicit skew-adjoint complex matrices in
[`ConcreteInstantiations.lean`](Papers/arxiv_2607_07692/ConcreteInstantiations.lean) and a proved sharp formulation.

1. **Missing outer sum `∑_{k=1}^n` in Dynkin's explicit BCH formula (`BBCHZ.tex:105-112`, Eq. (3))**
   - **Preprint text**: Fixes the tuple count to `k = n` pairs `(p_1, q_1), ..., (p_n, q_n)` with
     `p_i + q_i > 0` instead of summing over `1 ≤ k ≤ n` with `p_i + q_i > 0` and
     `∑_{i=1}^k (p_i + q_i) = n`.
   - **Mathematical note**: At `n = 2`, the `k = 2` sum over `{(1, 0, 0, 1), (0, 1, 1, 0)}` cancels
     identically to `0`, whereas `Φ_2(A, B) = (1/2) [A, B]` comes from `k = 1`.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_dynkin_eq_1_2` on
     `(matA, matB)`; full repaired theorem proved in `Papers.arxiv_2607_07692.bchPhi_eq_dynkinBchPhi`
     ([`BCHDynkin.lean`](Papers/arxiv_2607_07692/BCHDynkin.lean)).

2. **Missing factorial in general BCH recursion (`BBCHZ.tex:322`, Eq. (17))**
   - **Preprint text**: Writes `\frac{1}{(n-1)} \ad_A^{n-1} B = n\,\Phi_n + \mathcal{F}_{n-1}(\Phi_1, \dots, \Phi_{n-1})`.
   - **Mathematical note**: The power-series expansion of `M_1(t)` on `BBCHZ.tex:314` has coefficient
     `\frac{1}{(n-1)!}` in front of `\ad_A^{n-1} B`. For `n = 4`, `(1/3) \ad_A^3 B` differs from
     `4 \Phi_4 + [\Phi_1, \Phi_3] + \frac{1}{6}[\Phi_1, [\Phi_1, \Phi_2]]`.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_cons_terms_four` on
     `(matA, matB)`; proved with `1 / (n - 1)!` in `Papers.arxiv_2607_07692.adPow_eq_bchPhi_add_bchNonlinearF`
     ([`BCHTwoOperators.lean`](Papers/arxiv_2607_07692/BCHTwoOperators.lean)).

3. **Sign of residual series `\mathcal{R}^{[m]}(s)` (`BBCHZ.tex:478`, Eq. (28))**
   - **Preprint text**: Writes `\mathcal{R}^{[m]}(s) = \sum_{j=m}^{(m-1)m-2} r_j s^j` with
     `r_j = \sum_{\ell=2}^{m-1} \frac{1}{\ell!} \sum i_\ell \, \ad_{\Phi_{i_1}} \cdots \ad_{\Phi_{i_{\ell-1}}} \Phi_{i_\ell}`
     (Eq. (30), `BBCHZ.tex:495`).
   - **Mathematical note**: By Eq. (22) (`BBCHZ.tex:397`), the `\ad_{Z^{[m]}}^k \dot{Z}^{[m]}`
     sum carries a minus sign, so `\mathcal{R}^{[m]}(s) = -\sum_{j=m}^{(m-1)m-2} r_j s^j`. Norms
     `‖\mathcal{R}^{[m]}(s)‖` in subsequent bounds are unaffected (`‖-X‖ = ‖X‖`), and the explicit
     leading terms of `C_4^{[3]}` (`BBCHZ.tex:1010`) and `C_5^{[3]}` (`BBCHZ.tex:1012`) negate
     `r_3` and `r_4` inside their norms.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_exp_R_sign` at `m = 3, s = 1`
     on `(matA, matB)`; proved with `-∑` in `Papers.arxiv_2607_07692.bchResidual_eq_neg_sum_bchCoeffR`
     ([`BCHTwoOperators.lean`](Papers/arxiv_2607_07692/BCHTwoOperators.lean)).

4. **Triangle-inequality ordering in Eq. (31) (`BBCHZ.tex:498-504`)**
   - **Preprint text**: After stating Theorem 2.3 with `\int_0^t ‖\mathcal{R}^{[m]}(s)‖ ds` and
     `\frac{1}{m!}\int_0^t ‖\ad_{Z^{[m]}}^{m-1}\dot{Z}^{[m]}‖ ds` (`BBCHZ.tex:392-393`), Eq. (31)
     integrates before taking norms, yielding `\left\| \sum \frac{1}{j} r_{j-1} t^j \right\|` and
     `\frac{1}{m!}\left\| \sum \frac{1}{j} f_{j-1}^{(m-1)} t^j \right\|`.
   - **Mathematical note**: Since `‖∫_0^t f(s) ds‖ ≤ ∫_0^t ‖f(s)‖ ds`, pulling the norm outside the
     integral goes in the opposite direction of the triangle inequality and can produce a strictly
     smaller quantity than the integrals in Theorem 2.3. Applying the triangle inequality under the
     integral gives the valid termwise upper bound `\sum \frac{t^j}{j} \|r_{j-1}\| + \cdots`, which
     matches the explicit polynomial coefficients `C_j^{[m]}` (`BBCHZ.tex:506, 527, 1005`).
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_ref_b_integral_norm_step` on
     `(matA, matB2)`; termwise bound proved in `Papers.arxiv_2607_07692.bch_refined_polynomial_bound`
     ([`BCHTwoOperators.lean`](Papers/arxiv_2607_07692/BCHTwoOperators.lean)).

5. **Summation index typo in symmetric BCH truncation (`BBCHZ.tex:721`, Eq. (40))**
   - **Preprint text**: Writes `W^{[p+1]}(tA, tB) = \sum_{j=1}^{p+1} t^j W_p(A, B)`.
   - **Mathematical note**: The summand should read `W_j(A, B)` rather than `W_p(A, B)`, as shown by
     the expanded sum immediately to its right (`t W_1 + t^3 W_3 + \cdots + t^p W_p`).
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_def_W_index` at `p = 3, t = 1`
     on `(matA, matB)`; formalized with `W_j` in `Papers.arxiv_2607_07692.symBchTrunc`
     ([`SymmetricBCH.lean`](Papers/arxiv_2607_07692/SymmetricBCH.lean)).

6. **Generator rescaling in Theorem 5.1 (`BBCHZ.tex:756`)**
   - **Preprint text**: States that `C_{1,n}, C_{2,n}, C_{3,n}` in Theorem 5.1 are computed from
     Eq. (36) with `A_1 = A_3 = A, A_2 = B`.
   - **Mathematical note**: As established at `BBCHZ.tex:717, 739` and used in the `\ad_{A/2}^n`
     integrand of Theorem 5.1 (`BBCHZ.tex:749`), the symmetric splitting generators are
     `A_1 = A_3 = \frac{1}{2} A, A_2 = B`. With `A_1 = A_3 = A`, `C_{3,0} = 2A + B`, leaving a
     nonzero constant term `A ≠ 0` in `\mathcal{R}^{[p+1]}(0)`.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_thm3_residual_at_zero`;
     Theorem 5.1 is proved with `symGen A B = ![(1 / 2) • A, B, (1 / 2) • A]` in
     `Papers.arxiv_2607_07692.sym_bch_general_bound` ([`SymmetricBCH.lean`](Papers/arxiv_2607_07692/SymmetricBCH.lean)).

7. **Stage index lower bound in Algorithm 1 Step 3 (`BBCHZ.tex:804`, Algorithm 1)**
   - **Preprint text**: Restricts the recursive stage range `f_{n,k}` in Step 3 to `n ≥ 5, k ≥ n`.
   - **Mathematical note**: Step 4 (`BBCHZ.tex:811`) requires `f_{\lfloor(n-1)/2\rfloor, n-1}` for all
     `n ≥ 5`, starting with `f_{2, 4}` for `C_5 = \frac{1}{5} f_{2, 4}`. The stage index range in
     Step 3 should read `n ≥ 2, k ≥ n`.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_alg_zass_step3_range` on
     `(matA, matB)`; formalized for all `m ≥ 2` in `Papers.arxiv_2607_07692.zassF_rec`
     ([`Zassenhaus.lean`](Papers/arxiv_2607_07692/Zassenhaus.lean)).

8. **Absolute value of `t` for signed time in Zassenhaus bounds (`BBCHZ.tex:825, 868, 920-926, 936-937, 943`)**
   - **Preprint text**: Problem 2 explicitly takes `t ∈ ℝ`, while subsequent Zassenhaus upper bounds
     write bare odd powers `t^3`, `t^5`, `t^{q+1}`, `t^j` without `|t|`.
   - **Mathematical note**: When `t < 0` and odd-degree commutator terms do not vanish, the printed
     right-hand sides can be strictly negative while the operator-norm error on the left-hand side
     is nonnegative. Replacing `t` by `|t|` in the upper bounds restores validity for all `t ∈ ℝ`.
   - **Counterexamples & repairs**: `Papers.arxiv_2607_07692.erratum_zassenhaus_negative_t_two`
     (`q = 2, t = -1`) and `Papers.arxiv_2607_07692.erratum_zassenhaus_negative_t_three`
     (`q = 3, t = -10`); proved with `|t|` for all `t : ℝ` in `zassenhaus_bound`,
     `zassenhaus_bound_two`, `zassenhaus_bound_three`, and `zassenhaus_polynomial_bound` (together
     with `0 ≤ t` specializations in [`Zassenhaus.lean`](Papers/arxiv_2607_07692/Zassenhaus.lean)).

9. **Sign typo in `\ad_{-B}^j` in `M_{1,0}(t)` (`BBCHZ.tex:880`, Eq. (44))**
   - **Preprint text**: Prints `\ad_{_B}^j` in place of `\ad_{-B}^j` inside `M_{1,0}(t)`.
   - **Mathematical note**: In `\e^{-t\ad_B}\e^{-t\ad_A} B`, expanding both exponentials yields
     `\ad_{-B}^j \ad_{-A}^{n-j} B`. Using `\ad_B^j` violates the matching identity
     `M_{1,0}(t) = Z_{2,0}(t)` starting at `q = 3`.
   - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_expre_M1_sign` at `q = 3, t = 1`
     on `(matA, matB)`; proved with `adPow (-B) j` in `zassM10` and
     `Papers.arxiv_2607_07692.zassM10_eq_zassZ0` ([`Zassenhaus.lean`](Papers/arxiv_2607_07692/Zassenhaus.lean)).

10. **Uniform cutoff `\ell_j = ⌊q/j⌋` in `Z_{j,0}(t)` (`BBCHZ.tex:898-902, 914, 925, 943`, Eqs. (46) and (47))**
    - **Preprint text**: Defines `Z_{j,0}(t)` with a uniform upper limit `\ell_j - 1` where
      `\ell_j := ⌊q/j⌋` (`BBCHZ.tex:898-899`), and on `BBCHZ.tex:914` writes `G_{\ell_j}(t^2, C_j, Z_{j+1,0})`
      inside the norm estimate for `Z_{j,1}(t)` (instead of `t^j`, though norm bounds on `G_{\ell_j}`
      are independent of the first argument).
    - **Mathematical note**: For `q ≥ 4`, applying `\ad_{C_j}^k` uniformly up to `k = ⌊q/j⌋ - 1` to
      all monomials in `Z_{j+1,0}(t)` retains terms of degree `≥ q` (`t^4, t^5` at `q = 4, j = 2` since
      `\ell_2 = 2`), breaking `M_{1,0}(t) = Z_{2,0}(t)` and producing remainder degree `2q`
      exceeding the upper bound `2q - 1` of Eq. (47) (`8 > 7` at `q = 4`). Truncating each
      degree-`d` monomial of `Z_{j+1,0}(t)` (`j ≤ d ≤ q - 1`) at its exact degree-`< q` Taylor order
      `n_{j,d} = ⌊(q - 1 - d)/j⌋ + 1` restores `M_{1,0}(t) = Z_{2,0}(t)` and the exact degree range
      `q + 1 ≤ p ≤ 2q - 1` for all `q ≥ 2`.
    - **Counterexample & repair**: `Papers.arxiv_2607_07692.erratum_expre_Z1_cutoff` at `q = 4, t = 1`
      on `(matA, matB)`; proved in `zassOrder`, `zassZ0`, `zassM10_eq_zassZ0`, and
      `zassenhaus_polynomial_bound` ([`Zassenhaus.lean`](Papers/arxiv_2607_07692/Zassenhaus.lean)).

11. **Stray norm delimiters in Appendix A (`BBCHZ.tex:1015-1017`, `C_6^{[3]}` and `C_7^{[3]}`)**
    - **Preprint text**: Prints differences of norms `\| ... \| - \| ... \|` in `C_6^{[3]}`
      (`BBCHZ.tex:1015`) and the first summand of `C_7^{[3]}` (`BBCHZ.tex:1016`), plus an unbalanced
      `\|` inside the second summand of `C_7^{[3]}` (`BBCHZ.tex:1017`).
    - **Mathematical note**: Both expressions arise from single norms of commutator differences in
      `\frac{1}{36} ‖f_5^{(2)}‖` and `\frac{1}{42} ‖f_6^{(2)}‖`; taking differences of norms makes
      the printed quantities strictly negative on generic non-commuting skew-adjoint operators.
    - **Counterexamples & repairs**: `Papers.arxiv_2607_07692.erratum_appendix_C6_negative` on
      `3 × 3` matrices `(matA3, matB3)` and
      `Papers.arxiv_2607_07692.erratum_appendix_C7_first_term_negative` on `(matA, matB2)` (equals
      `-16/63 < 0`); the corrected single-norm expressions are formalized in `bchThreeC6`,
      `bchThreeC7`, and `bch_three_explicit_bound` ([`BCHExplicitBounds.lean`](Papers/arxiv_2607_07692/BCHExplicitBounds.lean)).

12. **Minor prose and caption slips (`BBCHZ.tex:205, 583`)**
    - `BBCHZ.tex:205` writes "self-adjoint operators" in prose where the displayed equations
      (`e^{tA}` unitary, `A^† = -A`) and surrounding context (`BBCHZ.tex:153, 213`)
      specify skew-adjoint generators `A ∈ skewAdjoint 𝒜`; formalized under `A ∈ skewAdjoint 𝒜`.
    - `BBCHZ.tex:583` (Figure 2 caption) prints "second-order" for the `m = 3` BCH approximation
      `Z^{[3]}(tA, tB)` shown in the plot and described in the surrounding text (`BBCHZ.tex:574-578`).

## Module Map

Root entry module: [`Papers/arxiv_2607_07692.lean`](Papers/arxiv_2607_07692/) (all project
declarations live in namespace `Papers.arxiv_2607_07692`).

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`LieExpressions.lean`](Papers/arxiv_2607_07692/LieExpressions.lean) | Nested commutators and homogeneous Lie polynomials (Secs. 1, 2.3, 4–6) | `adPow`, `BinaryLieExpr`, `MultiLieExpr`, `toRightNested`, `flattenPolyNormComb`, `evalBinaryPolyNormComb_le_flatten` |
| [`UnitaryEstimates.lean`](Papers/arxiv_2607_07692/UnitaryEstimates.lean) | Sec. 2.1–2.2 (Lemma 2.1, Lemma 2.2, Eqs. (13)–(14), Duhamel `dexp`) | `mem_unitary_of_hasDerivAt_skewAdjoint`, `unitary_ivp_diff_norm_le`, `unitary_ivp_diff_norm_le_abs`, `taylorAdRemainder`, `exp_smul_mul_exp_neg_smul_eq`, `norm_taylorAdRemainder_le`, `dexpIntegral`, `hasDerivAt_exp_comp` |
| [`BCHTwoOperators.lean`](Papers/arxiv_2607_07692/BCHTwoOperators.lean) | Sec. 1, Sec. 2.2–2.3 (Eqs. (4), (9), (17), (21), Theorem 2.3, Corollary 2.4 / Eq. (26), Eq. (31), `C_{m+1}^{[m]}`) | `bchPhi`, `adPow_eq_bchPhi_add_bchNonlinearF`, `bchPhi_two`..`bchPhi_five`, `lie_trotter_bound`, `bch_general_bound`, `bch_bound_two_sharp`, `bch_bound_two`, `bch_refined_polynomial_bound`, `bch_polynomial_bound`, `bchLeadingCoeff` |
| [`BCHExplicitBounds.lean`](Papers/arxiv_2607_07692/BCHExplicitBounds.lean) | Sec. 3 (Eqs. (32)–(33), `B_2^{[3]}`) and Appendix A (`Z^{[3]}`, Eq. (48), `C_4^{[3]}`..`C_8^{[3]}`) | `bchTwoErr`, `bchTwoB1`, `bchTwoB2`, `bch_two_err_le_B1`, `bch_two_err_le_B2`, `bchTrunc_three`, `bchThreeC4`..`bchThreeC8`, `bch_three_explicit_bound`, `bch_three_err_le_B1`, `bch_three_err_le_B2` |
| [`MultiOperatorBCH.lean`](Papers/arxiv_2607_07692/MultiOperatorBCH.lean) | Sec. 4 (Eqs. (34), (36)–(37), `V_{k,m}`, Theorem 4.1, `N = 2` reduction) | `expProd`, `multiC`, `multiV`, `norm_multiV_le`, `multiBchPhi`, `multiBchTrunc`, `multi_bch_general_bound`, `multi_bch_two_operators_bound` |
| [`TwoOperatorBridge.lean`](Papers/arxiv_2607_07692/TwoOperatorBridge.lean) | Sec. 2.3 (`C_{m+1}^{[m]}` isolation) and Sec. 4 (`N = 2` specialization reducing Theorem 4.1 to Theorem 2.3) | `multiBchPhi_pair_eq_bchPhi`, `multiBchTrunc_pair_eq_bchTrunc`, `multiBchResidual_pair_eq_bchResidual`, `bch_general_bound_of_multi`, `bch_polynomial_bound_with_leading` |
| [`BCHDynkinWordSeries.lean`](Papers/arxiv_2607_07692/BCHDynkinWordSeries.lean) | Sec. 1 (Eqs. (1)–(2)) and Sec. 2.2 formal BCH series ODE identification | `wsX0`, `wsX1`, `evalBinaryLieWS`, `bchPhiWS`, `bchSeriesWS`, `bchSeriesWS_eq_logOneAdd` |
| [`BCHDynkin.lean`](Papers/arxiv_2607_07692/BCHDynkin.lean) | Sec. 1 (repaired Dynkin formula, Eq. (3)) | `dynkinBchExpr`, `dynkinBchExpr_deg`, `dynkinBchPhi`, `dynkinBchPhi_def`, `bchPhi_eq_dynkinBchPhi` |
| [`SymmetricBCHSeries.lean`](Papers/arxiv_2607_07692/SymmetricBCHSeries.lean) | Sec. 5 (Eq. (39), `W_1`..`W_5`, parity `W_n(-A,-B)=(-1)^n W_n`) | `symGen`, `expProd_symGen`, `symBchW`, `symBchW_neg`, `symBchW_one`..`symBchW_five` |
| [`SymmetricBCH.lean`](Papers/arxiv_2607_07692/SymmetricBCH.lean) | Sec. 5 (`W_{2j}=0`, Eq. (40), Strang splitting bound, Theorem 5.1) | `symBchW_even_eq_zero`, `symBchTrunc`, `symBchTrunc_succ_of_odd`, `sym_bch_strang_bound`, `sym_bch_general_bound` |
| [`SymmetricBCHBounds.lean`](Papers/arxiv_2607_07692/SymmetricBCHBounds.lean) | Sec. 5 Corollary 5.2 (`S_j^{[p]}(A,B)`) | `symBchBoundCoeffList`, `symBchBoundCoeff`, `sym_bch_polynomial_bound` |
| [`Zassenhaus.lean`](Papers/arxiv_2607_07692/Zassenhaus.lean) | Sec. 1 (Eqs. (8), (10)) and Sec. 6 (Algorithm 1, Eqs. (41)–(47)) | `zassF`, `zassC`, `zassC_two`..`zassC_four`, `zassApprox`, `zassM10_eq_zassZ0`, `zassenhaus_bound`, `zassenhaus_bound_two`, `zassenhaus_bound_three`, `zassenhaus_polynomial_bound` |
| [`ConcreteInstantiations.lean`](Papers/arxiv_2607_07692/ConcreteInstantiations.lean) | Concrete C⋆-algebra sanity checks and source discrepancy counterexamples | `matrix_joint_nonvacuity`, `hilbert_clm_joint_nonvacuity`, `hilbert_space_clm_bounds`, `erratum_*` |
