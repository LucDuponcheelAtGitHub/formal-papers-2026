# Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vitaly Tarasov and Alexander Varchenko, *Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step* (`arXiv:2609.17742v2`).

## Source & Attribution

- **Title**: *Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step*
- **Author(s)**: Vitaly Tarasov, Alexander Varchenko
- **Copyright**: Copyright © 2026 Vitaly Tarasov, Alexander Varchenko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17742 (`arXiv:2609.17742v2`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, examples, and remarks in Sections 1.1, 2, 3, 4, 5, 6, Appendix A, and Appendix B of `arXiv:2609.17742v2` (`paper_1_2026-10-19.tex`), built directly on canonical `Mathlib` and `TauCeti` carriers (`LinearMap.GeneralLinearGroup`, `TauCeti.UqSl2`, `TauCeti.UqSl2.VermaModule`, `PiTensorProduct`, `LieAlgebra.SpecialLinear.sl`, `TauCeti.VermaModule`, `AddMonoidAlgebra`, `MvPolynomial`, and `IsPrimitiveRoot`). Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

Three literal-formula discrepancies identified in `arXiv:2609.17742v2` (missing $q^{2k\Lambda_m} \neq 1$ hypothesis in Appendix B Theorem `\ref{thm:basis}`, missing $\vartheta^{-1}$ factor in the $t_l$-shift identity of the Appendix A.5 Remark, and Section 4.2 $R$-matrix numerator negative powers of $q^2$) are documented with compiling Lean counterexamples in `## Formalization Notes` and `Papers/arxiv_2609_17742/Errata.lean`, and the corresponding results are proved in their sharp form.

## Formalization Notes

The following three discrepancies were identified while formalizing Vitaly Tarasov and Alexander Varchenko, *Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step* (`arXiv:2609.17742v2`, `paper_1_2026-10-19.tex`). Each item is accompanied by a compiling Lean 4 counterexample on the paper's actual mathematical carriers in `Papers/arxiv_2609_17742/Errata.lean` and by the sharp theorem proved in the corresponding module.

---

### 1. Missing $q^{2 k \Lambda_m} \neq 1$ hypothesis in Theorem `\ref{thm:basis}`

- **Source location (`arXiv:2609.17742v2`)**: Appendix B, Theorem `\ref{thm:basis}` (`L2450–2463`, specifically `L2452`).
- **Note**: `L2452` allows an arbitrary fixed $\Lambda = (\Lambda_1, \dots, \Lambda_n) \in \mathbb{C}^n$, omitting the condition $q^{2 k \Lambda_m} \neq 1$ (which is actually used in the proof via eq. `\eqref{B:ass}` at $i = m$, `L2541–2549`). When $\Lambda_m = 0$ for all $m$ (so $q^{k \Lambda_m} = 1$), $\tilde\Phi_1(t; z^0) = \kappa^k$ identically on the non-pole locus, so the Bethe ansatz equation $\tilde\Phi_1(t; z^0) = 1$ has zero solutions for every generic $\kappa$ with $\kappa^k \neq 1$.
- **Counterexample**: `Papers.arxiv_2609_17742.erratum_thm_basis_missing_hyp` (`Errata.lean`): for $\mu_i = q^{\Lambda_i} = 1$ and any $\kappa$ with $\kappa^k \neq 1$, $\tilde\Phi_1(t; z^0) \neq 1$ for every $t$ outside the pole locus.
- **Formalized statement**: `thm_basis_cofinite_kappa` (`MonodromyBasis.lean`) assumes `IsGenericBasisParams μ z0 k` (which encodes eq. `\eqref{B:ass}`, including $q^{2 k \Lambda_m} \neq 1$) and proves the eigenbasis statement with eigenvalue $+\tilde\Psi_m(u_i; z^0)$.

---

### 2. Missing $\vartheta^{-1}$ factor in the $t_l$-shift identity of the Appendix A.5 Remark

- **Source location (`arXiv:2609.17742v2`)**: Appendix A.5, Remark (`L2407–2421`, specifically `L2413`).
- **Note**: Under the assumptions of Theorem `\ref{thm VY BA}`, where $\vartheta^k = 1$ is arbitrary, `L2413` states $J(p t_l^0; z^0) = J(t^0; z^0)$. Shifting $t_l \mapsto p t_l$ in eq. `\eqref{Int cy}` shifts the summation index $j_l \mapsto j_l + 1 \pmod k$, introducing a factor of $\vartheta^{-1}$: $J(p t_l; z) = \vartheta^{-1} J(t; z)$. Thus the identity holds for $\vartheta = 1$ but fails whenever $\vartheta \neq 1$ and $J(t^0; z^0) \neq 0$.
- **Counterexample**: `Papers.arxiv_2609_17742.erratum_appendixA_remark_shift_t` (`Errata.lean`), at $n = 1, r = 1, k = 2, p = -1, \vartheta = -1, \Lambda = (1), \mu = -5/12, z^0 = (1), t^0 = (2)$: all hypotheses of Theorem `\ref{thm VY BA}` hold (`tildeXi = 0`) and $J(t^0; z^0) \neq 0$, yet $J(p t^0; z^0) = -J(t^0; z^0) \neq J(t^0; z^0)$.
- **Formalized statement**: `gaudinBetheVec_shift_t` (general $\vartheta^k = 1$) and `gaudinBetheVec_shift_t_one` ($\vartheta = 1$) in `CyclotomicGaudinBethe.lean`.

---

### 3. Negative powers of $q^2$ in the Section 4.2 $R$-matrix numerators $P$ and $Q$

- **Source location (`arXiv:2609.17742v2`)**: Section 4.2 (`L1479–1488`, specifically `L1486–1488`, under the Section 4.1 standing assumption $q \in \mathbb{C}^\times, q^2 \neq 1$ at `L1423`).
- **Note**: `L1486–1488` state that the numerators $P(x, q^2, q^{\Lambda_1}, q^{\Lambda_2})$ of $R_{\Lambda_1,\Lambda_2}(x)$ and $Q(x, q^2, q^{\Lambda_1}, q^{\Lambda_2})$ of $(R_{\Lambda_1,\Lambda_2}(x))^{-1}$ are polynomials in $x, q^2, q^{\Lambda_1}, q^{\Lambda_2}$ with integer coefficients. In weight $r \ge 2$, the intertwining relations introduce negative powers $q^{-2}$ (via $q^h (f^m v_\Lambda) = q^{\Lambda - 2m} f^m v_\Lambda$), so the numerators are polynomials in $x, q^{\Lambda_1}, q^{\Lambda_2}$ but Laurent polynomials in $q^2$, i.e., elements of $\mathbb{Z}[x, q^{\pm 2}, q^{\Lambda_1}, q^{\Lambda_2}]$.
- **Counterexamples** (`Papers/arxiv_2609_17742/Errata.lean`):
  - `Papers.arxiv_2609_17742.erratum_rmatrix_num_not_poly_q2`: at $(a, b) = (0, 2), (c, d) = (1, 1), \mu_1 = \mu_2 = 1, x = 2$, the numerator entry $P_{(0,2)\to(1,1)}(2, q^2, 1, 1) = q^2 - q^{-2}$ for all $q \neq 0$ with $q^2 \neq 1$ and $2 q^2 \neq 1$, which cannot agree with $P(q^2)$ for any polynomial $P \in \mathbb{C}[X]$.
  - `Papers.arxiv_2609_17742.erratum_rmatrix_inv_num_not_poly_q2`: symmetrically for $(R_{\mu_1,\mu_2}(x))^{-1}$, at $(a, b) = (2, 0), (c, d) = (1, 1), \mu_1 = \mu_2 = 1, x = 2$, $Q_{(2,0)\to(1,1)}(2, q^2, 1, 1) = 2(q^{-2} - q^2)$ for all $q \neq 0$ with $q^2 \neq 1$ and $q^2 \neq 2$, which cannot agree with $P(q^2)$ for any polynomial $P \in \mathbb{C}[X]$.
- **Formalized statement**: `mem_support_rMatrixNumLaurent`, `laurentEval4_rMatrixNumLaurent`, `mem_support_rMatrixInvNumLaurent`, and `rMatrixEntry_inv_eq_laurent` (`VermaRMatrix.lean`) prove that every monomial of $P$ and $Q$ has nonnegative exponents in $(x, q^{\Lambda_1}, q^{\Lambda_2})$ and an even integer exponent in $q$, i.e., $P, Q \in \mathbb{Z}[x, q^{\pm 2}, q^{\Lambda_1}, q^{\Lambda_2}]$, and evaluate identically to the $R$-matrix and inverse $R$-matrix numerators for all $(x, \mu_1, \mu_2) \in \mathbb{C}^3$ (and $x \neq 0$ for the inverse) with $q \neq 0$.

## Section-to-Module Mapping

| Paper Section | Content | Lean Module |
| --- | --- | --- |
| Sections 2, 3.1–3.7 | Invariant discrete connections, monodromy of resonance (Lemma 2.1, Corollary), rank-1 connections (Lemma 3.1), parallel transport, discrete Stokes (Lemma 3.2), integral representation (Theorems 3.3–3.6, Corollary 3.7, Theorem 3.8) | `Papers/arxiv_2609_17742/DiscreteConnection.lean` |
| Sections 3.8–3.9 | Cyclotomic Hamiltonians and semiclassical limit (Theorems 3.9–3.10, Corollaries 3.11–3.12), periodic solutions (Theorem 3.13, Corollary 3.14) | `Papers/arxiv_2609_17742/CyclotomicLimit.lean` |
| Sections 4.1–4.2 | Tensor product of $U_q(\mathfrak{sl}_2)$ Verma modules, weight spaces, trigonometric $R$-matrix $R_{\Lambda_1,\Lambda_2}(z)$ and $\mathbb{Z}[x, q^{\pm 2}, q^{\Lambda_1}, q^{\Lambda_2}]$ numerator structure | `Papers/arxiv_2609_17742/VermaRMatrix.lean` |
| Section 5.3 | $q$-integers/factorials, Hall–Littlewood symmetrization, weight function $W(t; z)$, binary $R$-intertwining | `Papers/arxiv_2609_17742/WeightFunction.lean` |
| Section 5.3 | Multivariate integer polynomiality of $(z_1 \cdots z_n)^r W_{\vec r}(t; z)$ via Vandermonde divisibility (eq. `\eqref{poly}`) | `Papers/arxiv_2609_17742/WeightPolynomiality.lean` |
| Sections 4.2, 5.3 | Site permutations, $n$-site weight-space $R$-matrix intertwining of $W(t; z)$ | `Papers/arxiv_2609_17742/WeightIntertwining.lean` |
| Section 4.2 | Yang–Baxter equation for $R_{\Lambda_1,\Lambda_2}(z)$ on arbitrary weight subspaces | `Papers/arxiv_2609_17742/YangBaxter.lean` |
| Sections 1.1, 4.3, 5.1–5.2 | Multiplicative discrete connections, rank-1 master connection (Lemmas 5.1–5.3), discrete qKZ operators $K_m(z)$, $n = 2, r = 1, p = -1$ motivating example matrices | `Papers/arxiv_2609_17742/MultConnection.lean` |
| Sections 4.3–4.4 | Flatness of the discrete qKZ connection, commutativity of qKZ monodromy operators (Lemma 4.1, Corollary) | `Papers/arxiv_2609_17742/QKZFlatness.lean` |
| Section 5.4 | Cyclic site-shift reduction and single-site coboundary construction | `Papers/arxiv_2609_17742/OneSiteCoboundary.lean` |
| Section 5.4, Appendix A.5 | Theorem 5.4 (explicit multiplicative integral representation $G_{l,m}(t; z)$, Laurent numerator and five-family denominator factorization, $q \to 1$ regularity) | `Papers/arxiv_2609_17742/IntegralRepCoboundary.lean` |
| Sections 5.5, 1.1 | Logarithmic coordinates (Lemma 5.5, Corollary 5.6), multiplicative Bethe eigenvectors and parallel transport (Corollary 5.7), motivating example eigenvector | `Papers/arxiv_2609_17742/QKZIntegralRep.lean` |
| Section 6.1 | Root-of-unity master function $F(t; z)$ (Lemma 6.1), Laurent polynomial expansion $W(t; z) F(t; z)$ | `Papers/arxiv_2609_17742/LaurentMaster.lean` |
| Section 6.2 | Laurent-polynomial flat sections with unit monodromy eigenvalues (Theorem 6.2), $r = 1, \Lambda_i = 1$ example | `Papers/arxiv_2609_17742/LaurentFlatSections.lean` |
| Appendix A.1–A.2, A.4 | Classical $\mathfrak{sl}_2$ Verma modules, classical trigonometric $r$-matrix $\Omega_{\Lambda_1,\Lambda_2}(z)$, $q = 1 - \varepsilon$ derivative of $R_{\Lambda_1,\Lambda_2}$ | `Papers/arxiv_2609_17742/ClassicalGaudinSetup.lean` |
| Appendix A.2, A.4 | Cyclotomic Gaudin Hamiltonians $\tilde X_m(z)$ and commutativity (Theorem A.1) | `Papers/arxiv_2609_17742/CyclotomicGaudinComm.lean` |
| Appendix A.3, A.5 | Semiclassical asymptotics of $\Phi_l, \Psi_m, W$, Bethe ansatz diagonalization of $\tilde X_m(z)$ (Theorem A.2), and Remark shift properties | `Papers/arxiv_2609_17742/CyclotomicGaudinBethe.lean` |
| Appendix B.1–B.3 | Rank-one functions, $r = 1$ weight function, large-$\kappa$ Bethe root asymptotics (Lemmas B.3–B.4, Corollary B.5) | `Papers/arxiv_2609_17742/MonodromyAsymptotics.lean` |
| Appendix B.4 | Cofinite-in-$\kappa$ Bethe determinant non-vanishing and pairwise distinctness of monodromy eigenvalues (unnumbered Remark) | `Papers/arxiv_2609_17742/MonodromyDetCofinite.lean` |
| Appendix B | Specialization Corollary B.2, basis of common monodromy eigenvectors for $r = 1$ (Theorem B.1 with explicit $q^{2k\Lambda_m} \neq 1$), and joint non-vacuity witnesses | `Papers/arxiv_2609_17742/MonodromyBasis.lean` |
| Formalization Notes | Compiling counterexamples for the three discrepancies in `arXiv:2609.17742v2` | `Papers/arxiv_2609_17742/Errata.lean` |
| Umbrella | Re-exports all modules of the formalization | `Papers/arxiv_2609_17742.lean` |
