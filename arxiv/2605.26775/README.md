# The $V/L$ Recursion for Macdonald's 7th Variation Schur Polynomials

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Darij Grinberg's paper *"The $V/L$ recursion for Macdonald's 7th Variation
Schur polynomials"* (`arXiv:2605.26775v2`, June 1, 2026). Every compiled definition, lemma,
proposition, remark, and theorem in `arXiv:2605.26775v2` is formalized and proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or unproved
hypotheses.

## Formalization Notes

- **Title**: *The $V/L$ recursion for Macdonald's 7th Variation Schur polynomials*
- **Author**: Darij Grinberg
- **Source**: `arXiv:2605.26775v2` (June 1, 2026), https://arxiv.org/abs/2605.26775

None.

## Source & Attribution

- **Title**: *The V/L recursion for Macdonald's 7th Variation Schur polynomials*
- **Author(s)**: Darij Grinberg
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/2605.26775 (`arXiv:2605.26775v2`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview

Over a finite field $F = \mathbb{F}_q$ and a commutative $F$-algebra $\mathbf{A}$, Macdonald's 7th
variation associates to each finite-dimensional $F$-vector subspace $V \subseteq \mathbf{A}$ and
each partition $\lambda$ an element $S_\lambda(V) \in \mathbf{A}$ defined universally as a quotient
$A_{\lambda + \delta} / A_\delta$ of $q$-alternants and invariant under $\mathrm{GL}(V)$. Given a
subspace $U \subseteq V$, the subspace polynomial $f_U(t) = \prod_{u \in U} (t + u)$ defines an
$F$-linear evaluation map $\widetilde{f}_U : \mathbf{A} \to \mathbf{A}$ whose image
$V \sslash U = \widetilde{f}_U(V)$ is the *internal quotient* of $V$ by $U$.

This formalization establishes all results of `arXiv:2605.26775v2` under standard Lean axioms:

1. **Skew $V \sslash L$ recursion** (Theorem 1.3): when $\mathbf{A}$ is an
   integral domain whose Frobenius endomorphism $\varphi(a) = a^q$ is bijective and
   $\ell(\lambda) < \dim_F V$, $\ell(\mu) < \dim_F V$,
   $$S_{\lambda/\mu}(V) = \sum_{L \subseteq V \text{ line}} S_{\lambda/\mu}(V \sslash L).$$
2. **Straight $V \sslash L$ recursion** (Theorem 1.1, conjectured by Macdonald
   as `(7.25 ?)`): over *any* integral domain $\mathbf{A}$ over $F$ (without assuming Frobenius
   surjectivity), whenever $\ell(\lambda) < \dim_F V$,
   $$S_\lambda(V) = \sum_{L \subseteq V \text{ line}} S_\lambda(V \sslash L),$$
   deduced from the skew recursion via perfect-closure embeddings and subspace-injective
   functoriality of $S_\lambda$ and $V \sslash U$.
3. **Macdonald's sum-over-flags formula** (Theorem 3.1, Macdonald `(7.24 ?)`):
   over any integral domain $\mathbf{A}$ over $F$, for an $n$-dimensional $F$-subspace
   $V \subseteq \mathbf{A}$ and a partition $\lambda$ with $\ell(\lambda) \le n$,
   $$S_\lambda(V) = \sum_{V = V_0 > V_1 > \dots > V_n = 0} \prod_{i=1}^n H_{\lambda_i}(V_{i-1} \sslash V_i).$$

Note that Lean's `YoungDiagram.rowLen` is 0-indexed (`i : ℕ`), whereas partitions in the paper are
1-indexed (`i_paper = i + 1`). Under this index translation, $\varphi^{\mu_j - j + 1}$ becomes
`frobeniusAlgEquiv F A hφ ^ ((mu.rowLen j : ℤ) - (j : ℤ))`, $\varphi^{\lambda_i - i}$ becomes
`frobeniusAlgEquiv F A hφ ^ ((lam.rowLen i : ℤ) - (i : ℤ) - 1)`, and the exponent
$\lambda_i + n - 1 - i$ in $\mathbf{q}(\lambda, \nu)$ becomes `lam.rowLen i + n - 2 - i`.

## Module Map

### Shared Background Modules (`PaperLib/Combinatorics/SymmetricFunction/SeventhVariation/`)

General theory of Macdonald's 7th variation of Schur functions and Frobenius perfect closures
(following I. G. Macdonald, *Schur functions: theme and variations*, 1992):

- `PerfectClosure.lean`: Nonnegative $q$-local integers `NonnegQLocal`, multivariate $q$-local
  polynomial algebra `MvQPoly n F`, and direct-limit perfection `ColimitFrobPerfection F A`, with
  bijectivity of Frobenius, domain preservation, and canonical isomorphism on `MvPolynomial (Fin n) F`.
- `Alternant.lean`: $q$-alternants `qAlternant`, Moore determinant factorization, universal
  quotients `mvSeventhSchur`, $\mathrm{GL}_n(F)$-invariance, subspace Schur elements
  `seventhSchur`, and complete/elementary specializations `seventhH` and `seventhE`.
- `InternalQuotient.lean`: Subspace $q$-polynomials `subspacePoly` ($f_U(t) = \prod_{u \in U}(t+u)$),
  additive/linear evaluation `subspaceEvalLinearMap`, internal quotients `internalQuotient`
  ($V \sslash U \cong V / U$ over integral domains), lattice order isomorphism, tower identity
  $(V \sslash T) \sslash (U \sslash T) = V \sslash U$, and nonzero vector products `nonzeroProd`.
- `JacobiTrudi.lean`: Upper-triangular $\mathbb{Z} \times \mathbb{Z}$ matrices `seventhHMatrix` and
  `seventhEMatrix`, mutual inversion (`(7.9)`), skew 7th-variation Schur elements `seventhSkewSchur`
  (`(7.11)`), dual Jacobi–Trudi formula (`(7.11')`), strip vanishing (`(7.12)`), and straight
  specialization $S_{\lambda/\varnothing}(V) = S_\lambda(V)$ (`(7.10)`).
- `Coproduct.lean`: Internal-quotient elementary/homogeneous coproducts (`(7.17)`), skew coproduct
  expansion (`(7.18)`), and 1-dimensional evaluations (`(7.22)`).

### Paper Modules (`Papers/arxiv_2605_26775/`, `namespace Papers.arxiv_2605_26775`)

- `Papers/arxiv_2605_26775.lean`: Umbrella module re-exporting all paper modules.
- `CauchyBinet.lean`: Appendix A.1 — Cauchy–Binet minor expansions over
  `Fin`, finite linear orders (`Fin u ↪o P`), strictly decreasing tuples (`StrictAnti`), the
  too-many-zeroes determinant vanishing lemma, upper-triangular Cauchy–Binet refinements on finite
  and locally finite orders (`triMul`), and partition determinant sign scaling.
- `Elementary.lean`: Section 2.1 — Projective-line vs. nonzero-vector sum identity, spanned-line nonzero product, finite-field power
  sum vanishing, low-degree multivariate polynomial sum vanishing over
  $F^n$, Frobenius-sum power vanishing on $V \setminus \{0\}$, and the combinatorial permutation gap lemma.
- `SkewTilde.lean`: Section 2.2 & Appendix A.1 — Definition and truncation independence of
  $\widetilde{S}_{\lambda/\mu}(U)$ (`seventhSkewTilde`), minor formula for
  $\mathbf{E}(U)$, row-difference and non-containment
  vanishing, and 1-dimensional line evaluation
  on and off vertical strips.
- `Recursion.lean`: Sections 1.3–1.5, 2.2–2.3 & Appendix A.2 — Skew tilde internal-quotient
  coproduct, vertical-strip Pieri expansion across a spanned line
  (`qStripExp`), main skew $V \sslash L$ recursion, perfect-closure properties, functoriality of
  $S_\lambda$ and $V \sslash U$, and Macdonald's
  unconditional straight $V \sslash L$ recursion.
- `FlagFactorization.lean`: Section 3.2 & Section 3.3 flag bijection — Descending ambient flag steps
  `completeFlagStep` and chain equivalence `completeFlagEquivDescendingChain` on
  `Module.CompleteFlag F n V`, flag product factorization of $\pi(V)$,
  1-dimensional Frobenius recurrence for $H_r(U)$, column peeling `peelColumn`
  ($\lambda \ominus 1$) and full-column Schur factorization, and the
  complete-flag bijection `completeFlagAboveLineEquiv` through $V \sslash L$.
- `SumOverFlags.lean`: Sections 3.1 & 3.3 — Finiteness of complete flags over a finite field and
  Macdonald's sum-over-flags formula in both `Module.CompleteFlag` and
  descending ambient chain formulations, together with intended-domain and boundary-sharpness
  witnesses over `ZMod 2`.

## Source-to-Lean Correspondence

| Paper item (`mcd7frec.tex`) | Lean declaration(s) in `Papers.arxiv_2605_26775` |
|:--- |:--- |
| Theorem 1.1 | `seventhSchur_eq_finsum_projectivization`, `seventhSchur_eq_finsum_lines` |
| Remark 1.2 | `mvQPoly_perfectClosure_properties`, `colimitFrobPerfection_properties`, `colimitFrobPerfection_mvPolynomial_equiv_mvQPoly` |
| Theorem 1.3 | `seventhSkewSchur_eq_finsum_projectivization`, `seventhSkewSchur_eq_finsum_lines` |
| Lemma 2.1 | `finsum_projectivization_eq_neg_finsum_nonzero`, `finsum_submodule_le_finrank_eq_one_eq_neg_finsum_span` |
| Lemma 2.2 | `nonzeroProd_span_singleton_eq` |
| Lemma 2.3 | `sum_pow_eq_zero_of_lt_card_sub_one`, `finsum_pow_eq_zero_of_lt_natCard_sub_one` |
| Lemma 2.4 | `sum_aeval_eq_zero_of_support_lt`, `sum_aeval_eq_zero_of_eq_zero_or_totalDegree_lt`, `sum_aeval_eq_zero_of_totalDegree_lt` |
| Lemma 2.5 | `sum_pow_frobenius_sum_nonzero_eq_zero`, `finsum_pow_frobenius_sum_nonzero_eq_zero` |
| Lemma 2.6 | `exists_not_sub_mem_unit_interval_of_perm_ne_one`, `exists_sub_ne_zero_and_ne_one_of_perm_ne_one` |
| Definition | `seventhSkewTilde`, `seventhSkewTilde_eq_det` |
| Lemma 2.8 | `seventhSkewTilde_eq_zero_unless_rowLen_sub_mem`, `seventhSkewTilde_eq_zero_of_not_forall_rowLen_sub_mem`, `seventhSkewTilde_eq_zero_of_not_le` |
| Lemma 2.9 | `seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip`, `seventhSkewTilde_of_finrank_eq_one_of_isVerticalStrip_range`, `seventhSkewTilde_of_finrank_eq_one_of_not_isVerticalStrip` |
| Lemma 2.10 | `seventhSkewSchur_internalQuotient_eq_finsum`, `seventhSkewSchur_internalQuotient_eq_finsum_finrank_internalQuotient`, `seventhSkewSchur_internalQuotient_eq_sum_Iic` |
| Lemma 2.11 | `qStripExp`, `seventhSkewSchur_internalQuotient_span_eq_finsum`, `seventhSkewSchur_internalQuotient_span_eq_sum` |
| Theorem 3.1 | `seventhSchur_eq_finsum_completeFlag`, `seventhSchur_eq_finsum_completeFlag_finrank`, `seventhSchur_eq_sum_completeFlag`, `seventhSchur_eq_finsum_descendingChain` |
| Lemma 3.2 | `nonzeroProd_eq_prod_completeFlag`, `nonzeroProd_eq_prod_descendingChain` |
| Lemma 3.3 | `nonzeroProd_mul_frobenius_seventhH_sub_one`, `nonzeroProd_mul_frobenius_seventhH_pred` |
| Lemma 3.4 | `peelColumn`, `seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_pow`, `seventhSchur_eq_neg_one_pow_mul_nonzeroProd_mul_frobenius` |
| Proposition A.1 | `det_submatrix_mul_fin` |
| Proposition A.2 | `det_submatrix_mul_orderEmb` |
| Proposition A.3 | `orderEmbEquivStrictAnti`, `det_submatrix_mul_strictAnti` |
| Too-many-zeroes lemma (Proof of A.4) | `det_eq_zero_of_submatrix_eq_zero` |
| Proposition A.4 | `det_submatrix_mul_upperTriangular` |
| Proposition A.5 | `triMul`, `triMul_eq_zero_of_lt`, `det_submatrix_triMul_upperTriangular` |
| Lemma A.6 | `det_neg_one_pow_partition_scale` |
| Lemma A.7 | `map_seventhSchur_of_injOn` |
| Lemma A.8 | `internalQuotient_map_linearEquiv`, `internalQuotient_map_linearEquiv_apply` |
