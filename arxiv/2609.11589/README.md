# Preservation of Log-Concavity Under Hadamard Products (`arXiv:2609.11589v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yanxin Liu and Jianxi Mao, *"Preservation of log-concavity under Hadamard products"* ([`arXiv:2609.11589v1`](https://arxiv.org/abs/2609.11589)), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Preservation of log-concavity under Hadamard products*
- **Author(s)**: Yanxin Liu, Jianxi Mao
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2609.11589 (`arXiv:2609.11589v1`); arXiv math.CO (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

Every formalizable result in `PLC_Hadamard.tex` (`arXiv:2609.11589v1`) is formalized with no `sorry`s and no extra axioms beyond Lean's standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Main theorem (`hasLogConcaveCoeffs_WPoly_mul`, `hasLogConcaveCoeffs_WPoly_prod`)**: For real polynomials $p, q \in \mathbb{R}[t]$, if the generating-function numerators $\mathcal{W}(p)$ and $\mathcal{W}(q)$ have nonnegative, log-concave coefficient sequences with no internal zeros (LC-NIZ), then $\mathcal{W}(p q)$ is LC-NIZ; by induction, the same holds for any finite product $\mathcal{W}(\prod_{a \in s} f(a))$.
- **Sharpness remark (`remark_sharpness_no_internal_zeros`)**: Verifies that for $p(t) = \binom{t + 3}{3} + \binom{t}{3}$ and $q(t) = t$, $\mathcal{W}(p)(x) = 1 + x^3$ and $\mathcal{W}(q)(x) = x$ are log-concave (with $\mathcal{W}(p)$ having internal zeros), while $\mathcal{W}(p q)(x) = 4 x + 3 x^3 + x^4$ fails log-concavity.
- **Ehrhart application (`hasLogConcaveCoeffs_hStarPoly_prodPolytope`, `hasLogConcaveCoeffs_hStarPoly_piPolytope`)**: Binary and arbitrary finite Cartesian products of lattice polytopes preserve the LC-NIZ property of $h^*$-polynomials.

## Section-to-Module Mapping

| Source section & label | Content | Lean module & key declarations |
|:--- |:--- |:--- |
| Sec. 1 (Definition 1.1, Eq. (1.1)) | LC-NIZ property and $\mathcal{W}(p)$ numerator | `Papers.arxiv_2609_11589.Defs` (`IsLCNIZFin`), `Papers.arxiv_2609_11589.WPolynomial` (`WPoly`, `one_sub_X_pow_mul_mk_eval_eq_WPoly`, `WPoly_unique`) |
| Sec. 1 (Theorem 1.2) | Preservation of LC-NIZ for $\mathcal{W}(pq)$ and finite products | `Papers.arxiv_2609_11589.Main` (`WPoly_mul_hadamard_identity`, `hasLogConcaveCoeffs_WPoly_mul`, `hasLogConcaveCoeffs_WPoly_prod`) |
| Sec. 2 (Eq. (2.1), Lemma 2.1) | Binomial basis expansion and kernel representation $H^{d_1, d_2}$ | `Papers.arxiv_2609_11589.WPolynomial` (`eq_sum_WPoly_coeff_mul_preHilbertPoly`, `preHilbertPoly_mul_preHilbertPoly`, `coeff_WPoly_mul_eq_sum`, `coeff_WPoly_mul_eq_diag_toeplitz_HMatrix`) |
| Sec. 2 (Lemma 2.2, Lemma 2.3, Proposition 2.4) | $\mathrm{TP}_2$ Toeplitz criterion, $\mathrm{TP}_2$/$\mathrm{RR}_2$ composition, $\mathrm{RR}_2$ of $H^{d_1, d_2}$ | `Papers.arxiv_2609_11589.WPolynomial` (`IsLCNIZFin.toeplitzMat_isTotallyNonnegOfOrder_two`, `toeplitzMat_square_isTotallyNonnegOfOrder_two_iff`, `isTotallyNonnegOfOrder_two_mul_rr2`, `HMatrix_isSignRegularOfOrderWith_two`) |
| Sec. 3 (Lemma 3.1, Lemma 3.2, Lemma 3.4) | Bernstein matrices $E_d, D_d$, binomial weights, LC-NIZ preservation | `Papers.arxiv_2609_11589.BernsteinKernel` (`matE`, `matD`, `matEMul`, `matDMul`, `IsLCNIZFin.matE_mulVec`, `IsLCNIZFin.matD_mulVec`) |
| Sec. 3 (Proposition 3.5, Corollary 3.6) | Continuous Bernstein–Beta limit and LC-NIZ preservation under $H^{d_1, d_2}$ and $(H^{d_1, d_2})^{\mathsf{T}}$ | `Papers.arxiv_2609_11589.BernsteinKernel` (`bernsteinBetaTransform`, `isLCNIZFin_bernsteinBetaTransform`, `HMatrix_mulVec_isLCNIZFin`, `HMatrix_transpose_mulVec_isLCNIZFin`) |
| Sec. 4 (Lemma 4.1) | Diagonal LC-NIZ criterion for $\mathrm{RR}_2$ matrices | `Papers.arxiv_2609_11589.WPolynomial` (`diagonal_isLCNIZFin_of_rr2`, `diagonal_isLCNIZ_of_rr2`) |
| Sec. 4 (Remark 4.2) | Counterexample without internal zero-freeness | `Papers.arxiv_2609_11589.Main` (`remark_sharpness_no_internal_zeros`) |
| Sec. 5 (Corollary 5.1) | Lattice polytope Cartesian product $h^*$-polynomial LC-NIZ preservation | `Papers.arxiv_2609_11589.Main` (`hasLogConcaveCoeffs_hStarPoly_prodPolytope`, `hasLogConcaveCoeffs_hStarPoly_piPolytope`) |
