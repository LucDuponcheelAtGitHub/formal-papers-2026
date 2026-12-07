# Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness (`arXiv:2610.37931v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 1, Equation `(1.2)` (`Gentrig_realrooted_v2.tex`, lines 754–757)**:
   - **Note**: Equation `(1.2)` prints the conserved quantity for $x'(t) = a y(t)^{q - 1}$, $y'(t) = b x(t)^{p - 1}$ as $b q \, x(t)^p - a p \, y(t)^q = b q x_0^p - a p y_0^p$, with exponent $p$ instead of $q$ on $y_0$ on the right-hand side.
   - **Formalization**: Differentiating $b q \, x(t)^p - a p \, y(t)^q$ gives $b q p \, x(t)^{p - 1} a y(t)^{q - 1} - a p q \, y(t)^{q - 1} b x(t)^{p - 1} = 0$, so the conserved value at $t = 0$ is $b q x_0^p - a p y_0^q$ (matching the formulas for $c$ and $d$ immediately below in line 759). Formalized in `GenHyperbolic.pqHyperbolicSol_conservation` (`Papers/arxiv_2610_37931/HyperbolicSystem.lean`).

2. **Section 2.1, Equation `(2.11)` (`Gentrig_realrooted_v2.tex`, lines 1660–1666)**:
   - **Note**: In the $p = q = 3$ discussion, Equation `(2.11)` writes $X_n^{\langle 3, 3 \rangle}(1, 1) = |\mathcal{T}_n^{\langle 3, 3 \rangle}| = n!$, using superscript $\langle 3, 3 \rangle$ instead of $\langle 2, 2 \rangle$ on $\mathcal{T}_n$.
   - **Counterexample and formalization**: For $n = 3$, $|\mathcal{T}_3^{\langle 3, 3 \rangle}| = 15 \ne 6 = 3!$ (`GenHyperbolic.card_arityParityTree_three_three_three` in `Papers/arxiv_2610_37931/CombinatorialInterp.lean`, proved by `decide`). Under the index shift $X_n^{\langle p, q \rangle} \leftrightarrow \mathcal{T}_n^{\langle p - 1, q - 1 \rangle}$ of Theorem `2.3` (stated in prose two lines earlier on line 1657 as $(2, 2)$-arity-parity trees), the sharp identity is $X_n^{\langle 3, 3 \rangle}(1, 1) = |\mathcal{T}_n^{\langle 2, 2 \rangle}| = n!$ (`GenHyperbolic.card_arityParityTree_two_two` and `GenHyperbolic.eval_one_one_genHypPoly_three_three` in `Papers/arxiv_2610_37931/CombinatorialInterp.lean`).

## Source & Attribution

- **Title**: *Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness*
- **Author(s)**: Bishal Deb
- **Copyright**: Copyright © 2026 Bishal Deb (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.37931 (`arXiv:2610.37931v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, propositions, lemmas, theorems, and corollaries of Bishal Deb, *Generalised hyperbolic polynomials: combinatorial interpretation and real-rootedness* (`arXiv:2610.37931v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_37931`:

1. **Differential System, Conservation Law, Maclaurin Series, and Special Cases (Sections 1, 1.2, 2.1)**:
   - The $(p, q)$-hyperbolic ODE system $x'(t) = a y(t)^{q - 1}$, $y'(t) = b x(t)^{p - 1}$, its conservation law $b q x(t)^p - a p y(t)^q = b q x_0^p - a p y_0^q$, the generalised Lamé curve $x(t)^p / c - y(t)^q / d = 1$, and its rescaling parameterisation via $(\cosh_{p, q}, \sinh_{p, q})$.
   - Uniqueness of solutions on open intervals containing $0$ via Picard–Lindelöf / Gronwall uniqueness, equality $(\cosh_{2, 2}, \sinh_{2, 2}) = (\cosh, \sinh)$, and higher-derivative formulas $\frac{d^n}{dt^n}\cosh_{p, q}(t) = X_n^{\langle p, q \rangle}(\cosh_{p, q}(t), \sinh_{p, q}(t))$ and $\frac{d^n}{dt^n}\sinh_{p, q}(t) = X_n^{\langle q, p \rangle}(\sinh_{p, q}(t), \cosh_{p, q}(t))$.
   - Convergent Maclaurin expansions of $\cosh_{p, q}(t)$ and $\sinh_{p, q}(t)$ on the disk $|t| < 1/\max(p, q)$, combinatorial exponential generating functions in terms of even-height and odd-height full arity-parity trees, diagonal multifactorial evaluations $X_n^{\langle p, p \rangle}(1, 1) = \prod_{j = 0}^{n - 1} (1 + (p - 2)j)$, derivative shifts at $p = 2$ and $q = 2$, and the Kuba–Panholzer differential equation $(F'(t))^2 = 2\Phi_k(F(t))$ for $F(t) = \cosh_{k + 1, 2}(t) - 1$.

2. **Generalised Hyperbolic Polynomials & Formal EGFs (Sections 1.1, 1.2)**:
   - The derivation $\Delta^{\langle p, q \rangle} = x^{p - 1}\frac{\partial}{\partial y} + y^{q - 1}\frac{\partial}{\partial x}$ on `MvPolynomial (Fin 2) R`, the polynomials $X_n^{\langle p, q \rangle}(x, y) = (\Delta^{\langle p, q \rangle})^n x$, small-$(p, q)$ evaluations, and formal exponential generating functions satisfying $\frac{d}{dt}\widehat{\cosh}_{p, q}(t) = \widehat{\sinh}_{p, q}(t)^{q - 1}$ and $\frac{d}{dt}\widehat{\sinh}_{p, q}(t) = \widehat{\cosh}_{p, q}(t)^{p - 1}$.

3. **Arity-Parity Trees & Combinatorial Interpretation (Section 2, Theorem 2.3)**:
   - Increasing $(k, l)$-arity-parity trees $\mathcal{T}_n^{\langle k, l \rangle}$ with height-parity weight $\mathrm{wt}(T)$ and full-arity subclasses $\mathcal{C}_n^{\langle k, l \rangle}$ and $\mathcal{S}_n^{\langle k, l \rangle}$.
   - Bijective proof of Theorem 2.3, $X_n^{\langle p, q \rangle}(x, y) = \sum_{T \in \mathcal{T}_n^{\langle p - 1, q - 1 \rangle}} \mathrm{wt}(T)$, via leaf-insertion / slot decomposition, yielding $X_n^{\langle p, q \rangle}(1, 0) = |\mathcal{C}_n^{\langle p - 1, q - 1 \rangle}|$, $X_n^{\langle p, q \rangle}(0, 1) = |\mathcal{S}_n^{\langle p - 1, q - 1 \rangle}|$, and $X_n^{\langle 3, 3 \rangle}(1, 1) = |\mathcal{T}_n^{\langle 2, 2 \rangle}| = n!$.

4. **Bijections with Bilabelled Trees and $(2, 2)$ Shifts (Section 2.2)**:
   - Explicit bijections $\mathcal{T}_{n + 1}^{\langle 2, l \rangle} \simeq \mathcal{T}_n^{\langle 1, l + 1 \rangle}$ (preserving weights up to an $x$-factor) and $\mathcal{C}_{2 n}^{\langle 1, l \rangle} \simeq \mathcal{B}_n^{\langle l \rangle}$ (bilabelled increasing trees of size $n$ with non-leaf out-degrees $\le l$), giving $X_{2 n}^{\langle 2, q \rangle}(1, 0) = |\mathcal{B}_n^{\langle q - 1 \rangle}|$.

5. **Reduced Polynomials, Interlacing Criteria, and Real-Rootedness (Sections 3, 3.1, 3.2)**:
   - Reduced polynomials $\widetilde{X}_n^{\langle p, q \rangle}(x, y)$ defined via the remainder decomposition $X_n^{\langle p, q \rangle}(x, y) = x^{r_n} y^{s_n} \widetilde{X}_n^{\langle p, q \rangle}(x^q, y^p)$, total degree formula, and inductive recurrence.
   - Strict root-interlacing criteria (`HasStrictInterlacingRoots`, Rolle's theorem for derivatives, and the Liu–Wang positive/nonpositive linear combination interlacing criterion).
   - Inductive proof that for all $p, q \ge 3$ and $n \ge 1$, the univariate specialization $\widetilde{X}_n^{\langle p, q \rangle}(x, 1)$ has simple negative real roots (`HasSimpleNegRoots` and `Polynomial.Splits`), strict ultra-log-concave coefficients (`HasStrictUltraLogConcaveCoeffsAt`), and unimodal coefficients (`IsUnimodalFin`).

## Module Map

| Paper Section | Lean Module | Key Declarations (`Papers.arxiv_2610_37931`) |
| --- | --- | --- |
| Sections 1.1–1.2 | [GenHyperbolicPoly.lean](Papers/arxiv_2610_37931/GenHyperbolicPoly.lean) | `GenHyperbolic.deltaOp`, `GenHyperbolic.genHypPoly`, `GenHyperbolic.genHypEGF`, `GenHyperbolic.derivative_genHypEGF`, `GenHyperbolic.genHypEGF_curve` |
| Section 2 (trees) | [ArityParityTree.lean](Papers/arxiv_2610_37931/ArityParityTree.lean) | `GenHyperbolic.ArityParityTree`, `GenHyperbolic.EvenFullTree`, `GenHyperbolic.OddFullTree`, `GenHyperbolic.weight` |
| Section 2.2 (bilabelled) | [BilabelledTree.lean](Papers/arxiv_2610_37931/BilabelledTree.lean) | `GenHyperbolic.BilabelledSlotTree`, `GenHyperbolic.BilabelledTree` |
| Section 2 (Theorem 2.3) | [CombinatorialInterp.lean](Papers/arxiv_2610_37931/CombinatorialInterp.lean) | `GenHyperbolic.genHypPoly_eq_sum_weight`, `GenHyperbolic.eval_one_zero_genHypPoly`, `GenHyperbolic.eval_zero_one_genHypPoly`, `GenHyperbolic.card_arityParityTree_two_two` |
| Section 3 (reduced poly) | [ReducedHyperbolicPoly.lean](Papers/arxiv_2610_37931/ReducedHyperbolicPoly.lean) | `GenHyperbolic.remR`, `GenHyperbolic.remS`, `GenHyperbolic.reducedHypPoly`, `GenHyperbolic.genHypPoly_eq_mul_powSubst_reducedHypPoly`, `GenHyperbolic.totalDegree_reducedHypPoly` |
| Section 3.1 (interlacing) | [LiuWangCriteria.lean](Papers/arxiv_2610_37931/LiuWangCriteria.lean) | `HasStrictInterlacingRoots`, `derivative_hasStrictInterlacingRoots`, `liuWang_strict_interlacing_of_pos_natDegree` |
| Section 2.2 (bijections) | [TreeBijections.lean](Papers/arxiv_2610_37931/TreeBijections.lean) | `GenHyperbolic.arityParityTreeTwoShiftEquiv`, `GenHyperbolic.evenFullTreeOneEquivBilabelledTree`, `GenHyperbolic.eval_one_zero_genHypPoly_two_eq_card_bilabelledTree` |
| Section 3.2 (real-rootedness) | [RealRootedness.lean](Papers/arxiv_2610_37931/RealRootedness.lean) | `reducedHypPolyUnivariate`, `reducedHypPolyUnivariate_hasSimpleNegRoots`, `reducedHypPolyUnivariate_splits`, `reducedHypPolyUnivariate_hasStrictUltraLogConcaveCoeffsAt`, `reducedHypPolyUnivariate_isUnimodalFin` |
| Sections 1, 1.2, 2.1 (ODE & series) | [HyperbolicSystem.lean](Papers/arxiv_2610_37931/HyperbolicSystem.lean) | `GenHyperbolic.IsPQHyperbolicSol`, `GenHyperbolic.pqHyperbolicSol_conservation`, `GenHyperbolic.isGenHyperbolicPair_unique_of_mem_Ioo`, `GenHyperbolic.iteratedDeriv_genHyperbolicPair_fst`, `GenHyperbolic.isGenHyperbolicPair_series`, `GenHyperbolic.coshPQSeries_eq_tsum_evenFullTree`, `GenHyperbolic.eval_one_one_genHypPoly_diag_eq_prod`, `GenHyperbolic.isGenHyperbolicPair_kubaPanholzer_ode` |
