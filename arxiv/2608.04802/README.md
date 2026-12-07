# Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah connection coefficients

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of `arXiv:2608.04802v2` (`Bernstein_qquadratic_v2.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`s and `0` external megatheorem assumptions.

## Formalization Notes

This section records two minor, localized source notes encountered while formalizing Iván Area, *"Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah connection coefficients"* (`arXiv:2608.04802v2`, `Bernstein_qquadratic_v2.tex`) under standard Lean axioms. Both admit immediate mathematical repairs and neither affects any main theorem or downstream result of the paper.

---

### 1. Proposition 3.1(i) (`Bernstein_qquadratic_v2.tex`, Section 3)

### Source statement

Assuming only $(b/a; q)_n \ne (a/b; q)_n$ and $n \ge 1$ (with implicit nonzero parameters $a, b \in \mathbb{C}^\times$), Proposition 3.1(i) asserts two conclusions for the binomial generalized-power sum
$$S_n(x; a, b) = \sum_{k=0}^n \binom{n}{k} \varphi_k(x; a \mid q)\,\varphi_{n-k}(x; b \mid q):$$
1. $S_n(\cdot; a, b)$ is not constant; and
2. no single common scalar multiple $c\,\widetilde{\mathcal{B}}^n_k$ makes the family a partition of unity (i.e., $c\,S_n \ne 1$ for all $c$).

### Note

The proof of Proposition 3.1(i) compares the two endpoint evaluations from Eq. (12):
$$S_n(x_0(a); a, b) = (ab; q)_n (b/a; q)_n, \qquad S_n(x_0(b); a, b) = (ab; q)_n (a/b; q)_n.$$
- Conclusion (2) ($\forall c,\; c\,S_n \ne 1$) holds **unconditionally** under $(b/a; q)_n \ne (a/b; q)_n$: if $(ab; q)_n = 0$, then $S_n(x_0(a); a, b) = 0$, so $c\,S_n(x_0(a); a, b) = 0 \ne 1$ for every $c$.
- Conclusion (1) ("$S_n$ is not constant"), however, requires the nonvanishing of the common factor $(ab; q)_n \ne 0$ (which holds automatically in the real regime $0 < a, b < 1$, $0 < q < 1$ noted in Proposition 3.1 and under hypothesis `(H1)` of Lemma 4.7 / Theorem 5.4). When $(ab; q)_n = 0$, both endpoint values vanish simultaneously, and at $n = 2$ one can choose $a, b \in \mathbb{C}^\times$ so that $S_2(\cdot; a, b) \equiv 0$ identically: taking $q = 1/2$, $r = -2 + \sqrt{3}$ ($r^2 + 4 r + 1 = 0$), $b = i \sqrt{2 / (-r)}$, and $a = r b$ gives $a b = 2$ (hence $(ab; 1/2)_2 = (2; 1/2)_2 = 0$) and $a^2 + b^2 + 8 = 0$, for which $S_2(x; a, b) = 0$ as a polynomial even though $(b/a; 1/2)_2 \ne (a/b; 1/2)_2$.

### Resolution in Lean

In `Papers/arxiv_2608_04802/ConnectionTheorem.lean`:
- `Papers.arxiv_2608_04802.prop_obstruction_no_scalar_partition_of_unity` proves $\forall c,\; c\,S_n \ne 1$ under the unamended hypotheses $a \ne 0$, $b \ne 0$, $(b/a; q)_n \ne (a/b; q)_n$.
- `Papers.arxiv_2608_04802.prop_obstruction_not_constant` proves $\forall c,\; S_n \ne C(c)$ with the explicit hypothesis $(ab; q)_n \ne 0$.
- `Papers.arxiv_2608_04802.prop_obstruction_const_counterexample` proves the explicit $n = 2$, $q = 1/2$ counterexample where $(b/a; 1/2)_2 \ne (a/b; 1/2)_2$ and $S_2 \equiv 0$.
- All downstream uses (`thm_dichotomy`, `prop_obstruction_unique_unity`, `prop_obstruction_sign_changing`) operate under `BasisHypotheses` / `HypothesesH` or $0 < a, b < 1$, where $(ab; q)_n \ne 0$ holds automatically.

---

### 2. Remark 3.2 (`Bernstein_qquadratic_v2.tex`, Section 3)

### Source statement

Comparing the unity expansion $1 = \sum_{k=0}^n \pi_{n,k}\,\widetilde{\mathcal{B}}^n_k$ with the Askey--Wilson Bernstein basis of Simeonov and Goldman (2019, Eq. (6.19)), Remark 3.2 displays the identity
$$\binom{n}{k}\pi_{n,k} = \frac{(-1)^k\,q^{-\binom{k}{2}}\,(ab)^{-k}\,\begin{bmatrix} n \\ k \end{bmatrix}_q}{(a/b; q)_n\,(q^{n-k}/(ab); q^{-1})_k\,(q^{-k}/(ab); q)_{n-k}} \qquad (\text{as printed}).$$

### Note

Under the paper's parameter convention (Eq. (33), where $\pi_{n,0} = \big[(b/a; q)_n (ab; q)_n\big]^{-1}$ and $\pi_{n,n} = \big[(a/b; q)_n (ab; q)_n\big]^{-1}$), the printed right-hand side omits the parameter inversion $b \mapsto b^{-1}$ relative to Simeonov and Goldman (2019, Eq. (6.19)): at the paper's Table 1 parameters $(a, b, c, d, q) = (3/10, 1/5, 3/20, 1/10, 3/5)$ with $n = 1$ and $k = 0$, the left-hand side evaluates to $\binom{1}{0}\pi_{1,0} = \big[(2/3)(47/50)\big]^{-1} = 150/47$, whereas the literal printed right-hand side evaluates to $\big[(1 - 3/2)(1 - 50/3)\big]^{-1} = 6/47 \ne 150/47$. Applying the inversion $b \mapsto b^{-1}$ to the printed right-hand side yields the exact identity
$$\binom{n}{k}\pi_{n,k} = \frac{(-1)^k\,q^{-\binom{k}{2}}\,(b/a)^k\,\begin{bmatrix} n \\ k \end{bmatrix}_q}{(ab; q)_n\,(b/a\,q^{n-k}; q^{-1})_k\,(b/a\,q^{-k}; q)_{n-k}},$$
which matches Eq. (33) for all $0 \le k \le n$ and extends smoothly across the removable singularity $1 - \frac{b}{a} q^{n-k} = 0$.

### Resolution in Lean

In `Papers/arxiv_2608_04802/ConnectionPrefactors.lean`:
- `Papers.arxiv_2608_04802.rem_SG_literal_rhs_ne` proves the concrete Table 1 counterexample at $(a, b, c, d, q) = (3/10, 1/5, 3/20, 1/10, 3/5)$, $n = 1$, $k = 0$ (`150 / 47 ≠ 6 / 47`) to the literal printed right-hand side `remSGLiteralRHS`.
- `Papers.arxiv_2608_04802.piPrefactorContinued` defines the repaired rational-continuation prefactor $\pi_{n,k}^{\mathrm{cont}}$, `HypothesesH.piPrefactor_eq_piPrefactorContinued` proves $\pi_{n,k} = \pi_{n,k}^{\mathrm{cont}}$ for all $0 \le k \le n$ under `HypothesesH`, and `remSGLiteralRHS_inv_eq_choose_mul_piPrefactorContinued` and `HypothesesH.remSGLiteralRHS_inv_eq_choose_mul_piPrefactor` prove that substituting $b \mapsto b^{-1}$ in `remSGLiteralRHS` repairs the identity identically.

## Source & Attribution

- **Title**: *Bernstein-type bases on $q$-quadratic lattices and Askey--Wilson / $q$-Racah connection coefficients*
- **Author(s)**: Iván Area
- **Copyright**: Copyright © 2026 Iván Area (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.04802 (`arXiv:2608.04802`); arXiv math.CA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

On the linear lattice $\{0, \dots, N\}$, the discrete Bernstein polynomials $b^n_k(N, X)$ simultaneously form a nonnegative partition of unity (by the falling-factorial Chu--Vandermonde identity) and carry closed-form discrete Hahn connection coefficients (Rubinstein--Area--Godoy--Zarzo, 1998). Area (`arXiv:2608.04802v2`) proves that on the $q$-quadratic Askey--Wilson lattice ($q \neq 1$), these two properties split across two distinct degree-$n$ bases:

1. **Spectral / affine Bernstein basis** ($\mathcal{B}^n_k$, Sections 4.1--4.2): constructed in the lattice variable $x(s) = \frac{1}{2}(q^s + q^{-s})$ (Definition 4.1), it satisfies all classical geometric Bézier properties (P1)--(P5) (Proposition 4.2), degree elevation and de Casteljau recursion (Proposition 4.3), and the complete classification of the first-order divided-difference / averaging ladder (Theorem 4.4), while failing the Askey--Wilson weight-shift mechanism (Proposition 4.5; see also Conjecture 4.6).
2. **Generalized-power Bernstein basis** ($\widetilde{\mathcal{B}}^n_k(x; a, b) = \binom{n}{k} \varphi_k(x; a \mid q)\,\varphi_{n-k}(x; b \mid q)$, Sections 3, 4.3, and 5): linearly independent with explicit Vandermonde determinant (Lemma 4.7), closed under the meromorphic and $L^1([0, \pi])$ Askey--Wilson weight shift (Lemma 5.1, Corollary 5.2), and carrying explicit closed-form $q$-Racah connection coefficients (Theorem 5.4, Remarks 5.5--5.6), while obstructed from forming a positive partition of unity (Proposition 3.1).
3. **Askey-scheme limit hierarchy** (Section 6): exponential scaling as $q \uparrow 1$ recovers the Wilson--Racah connection identity (Proposition 6.1), and asymptotic scaling $b = \Lambda \to \infty$, $c = \widehat{c}/\Lambda$ degenerates the normalized connection polynomial from $q$-Racah to $q$-Hahn on $q^{-k}$ (Proposition 6.2), completing the structural dichotomy (Theorem 4.8).

Two minor repairable source discrepancies (in Proposition 3.1(i) when $(a b; q)_n = 0$ and in a missing $b \mapsto b^{-1}$ inversion in the displayed comparison formula of Remark 3.2) are verified with explicit counterexamples and exact repairs; see [Formalization Notes](#formalization-notes). No key results are refuted or omitted.

## Reusable `PaperLib` Infrastructure Added

| `PaperLib` Module | Principal Declarations | Mathematical Scope |
|:--- |:--- |:--- |
| `PaperLib.Analysis.SpecialFunctions.Hypergeometric.BasicSeries` | `Hypergeometric.terminatingBasic`, `Hypergeometric.terminating3Phi2`, `Hypergeometric.terminating4Phi3` | Terminating basic hypergeometric series ${}_r\phi_s$, ${}_4\phi_3 \to {}_3\phi_2$ degeneration, cocompact $q$-Pochhammer asymptotics, and $q \to 1^-$ limits to ${}_4F_3(1)$. |
| `PaperLib.Analysis.OrthogonalPolynomials.QRacah` | `Polynomial.qRacahPoly`, `Polynomial.qRacahOp`, `Polynomial.qHahnPoly` | $q$-Racah polynomials on $q$-quadratic grids, second-order $q$-difference eigenvalue equation, $q$-Hahn polynomials, and $q$-Hahn / Racah limits. |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Basic` | `Polynomial.askeyWilsonMonomial`, `Polynomial.askeyWilsonPoly`, `Polynomial.askeyWilsonMonomialBasis` | Askey--Wilson generalized-power monomials and polynomials, Joukowsky Laurent evaluations, anchor evaluations, degree, leading coefficient, and `degreeLE` basis. |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.DifferenceOperator` | `Polynomial.askeyWilsonEigenvalue`, `Polynomial.askeyWilsonOp`, `Polynomial.askeyWilsonForwardShift` | Symmetric Laurent $q$-shift algebra, Askey--Wilson second-order divided-difference operator, monomial action, forward shift, and eigenvalue theorem $\mathcal{L} p_m = \lambda_m p_m$. |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Weight` | `Polynomial.askeyWilsonLaurentWeight`, `Polynomial.askeyWilsonTrigWeight`, `Polynomial.askeyWilsonPairing` | Meromorphic Laurent weight, trigonometric weight on $[0, \pi]$, continuity, parameter-shift identities, and bilinear pairing. |
| `PaperLib.Analysis.OrthogonalPolynomials.AskeyWilson.Orthogonality` | `Polynomial.askeyWilsonPairing_askeyWilsonPoly_eq_zero`, `Polynomial.askeyWilsonNormSq_eq` | Formal constant-term Askey--Wilson integral via bilateral $q$-Dougall--Ramanujan ${}_6\psi_6$, contour deformation to $[0, \pi]$, $L^2$ orthogonality, and exact diagonal norm. |

## Paper Module & Source Correspondence Inventory

Umbrella module: `Papers/arxiv_2608_04802.lean` (`namespace Papers.arxiv_2608_04802`).

| Source Section / Result (`Bernstein_qquadratic_v2.tex`) | Paper Module (`Papers/arxiv_2608_04802/`) | Principal Lean Declarations |
|:--- |:--- |:--- |
| §2.2 (Eqs. (5)--(7)) | `LatticeOperators.lean` | `joukowsky`, `latticeDivDiff`, `latticeAvg`, `latticeStepSq`, `quadraticLattice`, `qQuadraticLattice`, `qQuadraticLattice_step_sq`, `latticeDivDiff_mul`, `latticeAvg_mul`, `qQuadAvg`, `qQuadDivDiff` |
| §2.2 (Eqs. (6), (8)) | `LatticeCalculus.lean` | `qQuadDivDiff_mul`, `qQuadAvg_mul`, `degree_qQuadAvg`, `degree_qQuadDivDiff`, `qQuadDivDiff_askeyWilsonMonomial`, `qQuadAvg_askeyWilsonMonomial` |
| §4.1--4.2, Definition 4.1 (Eq. (14)), Propositions 4.2--4.3 (Eq. (15)) | `SpectralBernstein.lean` | `barycentricU`, `barycentricV`, `grevilleAbscissa`, `affineBernsteinPoly`, `affineBernsteinBasis`, `sum_affineBernsteinPoly`, `eval_affineBernsteinPoly_nonneg`, `bezierCurve_mem_convexHull`, `eval_affineBernsteinPoly_left`, `eval_affineBernsteinPoly_right`, `eval_affineBernsteinPoly_symm`, `affineBernsteinPoly_degree_elevation`, `deCasteljau_eval` |
| §4.2, Theorem 4.4 (Eqs. (16)--(22)) | `SpectralLadder.lean` | `spectralBernsteinPoly`, `isCoprime_qQuadDivDiff_qQuadAvg_spectralBernstein`, `spectralBernstein_ladder_iff`, `finrank_ladderSolutionSubmodule`, `classical_spectralBernstein_ladder`, `tendsto_qQuadDivDiff_one`, `tendsto_qQuadAvg_one` |
| §3, Remark 3.2 & §5.3 (Eqs. (33)--(34), Table 1) | `ConnectionPrefactors.lean` | `BasisHypotheses`, `HypothesesH`, `table1_hypothesesH`, `table1_hypothesesH_eight`, `piPrefactor`, `piPrefactorContinued`, `omegaPrefactor`, `rem_SG_literal_rhs_ne`, `remSGLiteralRHS_inv_eq_choose_mul_piPrefactorContinued`, `HypothesesH.remSGLiteralRHS_inv_eq_choose_mul_piPrefactor` |
| §5.3, Lemma 5.3 (Eq. (31)) & Appendix A, Propositions A.1--A.4 | `TridiagonalBand.lean` | `connAlpha`, `connBeta`, `connGamma`, `connDelta`, `connNode`, `connEigenvalue`, `bandB`, `bandA`, `bandD`, `gaugeRho`, `gaugeSeq`, `gaugedB`, `gaugedD`, `prop_residues_bandD`, `prop_residues_bandB`, `prop_BD_gaugedB`, `prop_BD_gaugedD`, `prop_diag`, `prop_telescope`, `step1H_eq_tridiag_rat` |
| §3 (Eq. (12)), §4.2--4.3 (Proposition 4.5, Conjecture 4.6, Lemma 4.7, Eqs. (24)--(25)), §5.1--5.3 (Lemma 5.1, Corollary 5.2, Eqs. (26), (36)) | `GeneralizedPowerBasis.lean` | `unnormGenPower`, `genPowerBernstein`, `binomialGenPowerSum`, `det_genPowerEvalMatrix`, `det_genPowerEvalMatrix_ne_zero_iff`, `BasisHypotheses.genPowerBasis`, `connC`, `BasisHypotheses.connA`, `unnormGenPower_mul_askeyWilsonLaurentWeight`, `unnormGenPower_mul_askeyWilsonTrigWeight`, `shiftedMoment`, `connC_eq_choose_div_normSq_mul_shiftedMoment`, `prop_spectralnotOP_no_weight_shift`, `AskeyWilsonSpectralConnectionConjecture`, `spectralNotOPConjecture_iff`, `exists_askeyWilson_spectralBernstein_orthogonal_eval_one`, `HypothesesH.askeyWilsonOp_unnormGenPower` |
| §3, Proposition 3.1 & §5.3, Theorem 5.4 (Eqs. (32), (42), (48)), Remark 5.5 | `ConnectionTheorem.lean` | `HypothesesH.step2_unnormConnA_recurrence`, `HypothesesH.step4_gauged_recurrence`, `gaugedMatrix`, `HypothesesH.qRacahEigenbasis`, `HypothesesH.thm_explicit_connA`, `eval_qRacahPoly_connNode_eq_terminating4Phi3`, `HypothesesH.thm_explicit_expansion`, `BasisHypotheses.sum_piPrefactorContinued_genPowerBernstein`, `qPochhammer_ba_pos_ab_neg`, `prop_obstruction_no_scalar_partition_of_unity`, `prop_obstruction_not_constant`, `prop_obstruction_const_counterexample`, `BasisHypotheses.prop_obstruction_unique_unity`, `prop_obstruction_sign_changing` |
| §5.3, Remark 5.6 (Eqs. (50)--(51)) & §7 (applications, CST parameterization, coordinate conversion) | `IndexOrthogonality.lean` | `symmWeight`, `HypothesesH.diagonal_symmWeight_mul_gaugedMatrix`, `indexOrthWeight`, `HypothesesH.sum_indexOrthWeight_connA_eq_zero_of_ne`, `HypothesesH.sum_indexOrthWeight_connA_self_ne_zero`, `cstClassFunction`, `BasisHypotheses.askeyWilsonToGenPowerCoords`, `HypothesesH.sum_askeyWilson_eq_sum_genPowerBernstein`, `table1_n8_exact_conversion` |
| §3 (Eq. (11)), §4.3, Theorem 4.8 & §6, Propositions 6.1--6.2 | `AskeySchemeLimits.lean` | `wilsonGenPower`, `complexWilsonPoly`, `wilsonPiPrefactor`, `wilsonOmegaPrefactor`, `prop_racahlimit_complex`, `prop_racahlimit_real`, `tendsto_qRacah_qLinear_qHahn`, `tendsto_omegaPrefactor_qLinear`, `tendsto_piPrefactor_qLinear`, `prop_limits_qHahn_degeneration`, `sum_choose_descPochhammer_eval`, `discreteBernsteinPoly`, `hahnPoly_eq_sum_discreteBernsteinPoly`, `thm_dichotomy`, `dichotomy_table1_witness` |
