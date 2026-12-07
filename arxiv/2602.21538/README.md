# Normal-Ordered Equivalent of the Weyl Ordering of $\hat{q}^j \hat{p}^k$ (`arXiv:2602.21538v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Hendry M. Lim, *Normal-ordered equivalent of the Weyl ordering of $\hat{q}^j \hat{p}^k$* (`arXiv:2602.21538v1`), in `namespace Papers.arxiv_2602_21538`, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems or conjecture axioms.

## Source & Attribution

- **Title**: *Normal-ordered equivalent of the Weyl ordering of $\hat{q}^j \hat{p}^k$*
- **Author(s)**: Hendry M. Lim
- **Copyright**: Copyright © 2026 Hendry M. Lim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21538 (`arXiv:2602.21538v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Carriers & Shared Foundations

- **Universal Weyl algebra & PBW basis**: `WeylAlgebra ℂ Unit`, `IsWeylPair`, `WeylAlgebra.lift`, `WeylAlgebra.mapRingHom`, and `WeylAlgebra.universalPbwBasis` from `PaperLib.RingTheory.WeylAlgebra.{Presentation,Simplicity,UniversalPBW}`.
- **Bessel numbers**: `Nat.besselNumber` and `Nat.two_pow_mul_factorial_mul_factorial_mul_besselNumber` from `PaperLib.Combinatorics.BesselNumber.Basic`.
- **Standard algebraic/combinatorial infrastructure**: `MvPolynomial`, `Polynomial`, `Multiset.esymm`, `Finset.esymm_map_val`, `Equiv.Perm`, and `LinearIndependent` from `Mathlib`.

## Mathematical Scope & Key Results

1. **Ladder operators, Weyl ordering, and forced orderings (`Defs.lean`, `WeylModel.lean`)**:
   - Bidirectional algebraic conversions `annihilationOfQP`, `creationOfQP`, `qOfLadder`, `pOfLadder`, with CCR equivalence (`ccr_ladder_of_qp`, `ccr_qp_of_ladder`) for any `0 < ℏ` in any `[Ring A] [Algebra ℂ A]`.
   - Distinct Weyl ordering `weylOrderDistinct` (`N_{jk} = \binom{j+k}{j}`), linear Weyl quantization `weylQuantize` (`Eq. (125)`), forced ordering `weylOrderForced`, and `weylOrderForced_eq_weylOrderDistinct`.
   - Concrete self-adjoint canonical model in `WeylAlgebra ℂ Unit` (`weylQ`, `weylP`, `weylStar`, `pbw_normalMonomial_linearIndependent`, and non-vacuity witness `canonical_pair_inhabited_nondegenerate`).

2. **Supplementary combinatorics (`Combinatorics.lean`)**:
   - Exact permutation sum `sum_perm_aeval_etaPoly` (`Eq. (163)`), `lambdaCoeff_eq_factorial_div`, and `xiCoeff_eq_div` linking the concatenated Bessel-scaled Pascal triangle (`xiCoeff`) to `Nat.besselNumber`.
   - Explicit `j + k = 3` evaluations (`aeval_etaPoly_three_one_zero`, `aeval_etaPoly_three_one_one`, `sum_perm_aeval_etaPoly_three_one_one`).
   - Alternating-sign Vandermonde convolution and truncated binomial/falling-factorial identities for `\zeta_{jkuv}` (`zetaSum_eq_coeff_poly`, `zetaSum_eq_alternating_vandermonde`, `zetaSum_eq_stepIndicator`, `zetaSum_eq_truncChoose`, `zetaSum_eq_Icc`, `zetaSum_eq_descFactorial`), plus all explicit `p + q = 0..5` specializations (`zetaSum_case_zero` through `zetaSum_case_five`).

3. **Main theorem, symmetry, and bivariate quantization (`MainTheorem.lean`)**:
   - General sign-product normal ordering `generalSignProduct_eq_normalOrder` (`Eq. (157)`) and explicit `j + k = 3` expansion `generalSignProduct_three` (`Eq. (267)`).
   - Main normal-ordered Weyl formulas `weylOrderDistinct_eq_normalOrder`, `weylOrderForced_eq_normalOrder`, `weylOrderDistinct_eq_normalOrder_of_ladder` for arbitrary `0 < ℏ` (restoring `\hbar^{(j+k)/2}`), plus natural-units (`ℏ = 1`) forms `weylOrderDistinct_eq_normalOrder_unit` and `weylOrderForced_eq_normalOrder_unit` (`Eqs. (196), (199)`).
   - PBW uniqueness of the coefficients in `WeylAlgebra ℂ Unit` (`weylOrderDistinct_normalOrder_coeff_unique`).
   - Conjugate-transpose symmetry `zetaSum_symm`, `hCoeff_symm` (`Eq. (211)`), vanishing of middle coefficients for odd `j, k` (`hCoeff_odd_mid_eq_zero`, `Eq. (214)`), and self-adjointness `weylStar_weylOrderDistinct` / `weylStar_normalOrder_pair`.
   - Bivariate polynomial quantization formulas `weylQuantize_eq_normalOrder` and expectation-value form `map_weylQuantize_eq_normalOrder` (`Eq. (125)`).

4. **Alternative methods and consistency (`AlternativeMethods.lean`, `Consistency.lean`)**:
   - Self-contained proofs of Cahill–Glauber's formula `cahill_glauber_weylOrder` (`Eq. (228)`) and Blasiak's boson-string normal-ordering theorem `bosonString_eq_normalOrder_nonneg` / `bosonString_eq_normalOrder_neg` (`Eqs. (234)–(252)`), together with expansions `weylOrderDistinct_eq_sum_weylOrderDistinct_ladder` and `weylOrderDistinct_eq_sum_bosonString_ladder`.
   - Term-by-term consistency of both alternative methods with `hCoeff` and the Main Theorem (`weylOrderDistinct_eq_cahillGlauberNormalOrder`, `cahillGlauberWeylCoeff_eq_hCoeff`, `cahillGlauberNormalOrder_eq_mainTheorem`, `weylOrderDistinct_eq_blasiakWeylNormalOrder`, `blasiakWeylCoeff_eq_hCoeff`, and `blasiakWeylNormalOrder_eq_mainTheorem`).

## Formalization Notes

Two minor repairable discrepancies in `arXiv:2602.21538v1` are counterexample-verified under standard Lean axioms and repaired across all downstream theorems:

- **Reduced Planck constant scaling in Eqs. (150), (156), and (199)** (`preprint_1.tex:135,150,156,199`, `arXiv:2602.21538v1`): Eq. (135) defines $\hat{a} = (\hat{q} + i\hat{p})/\sqrt{2\hbar}$ for general $\hbar > 0$ (giving $\hat{q} = \sqrt{\hbar/2}(\hat{a}^\dagger + \hat{a})$ and $\hat{p} = i\sqrt{\hbar/2}(\hat{a}^\dagger - \hat{a})$), whereas Eqs. (150), (156), and (199) implicitly take natural units $\hbar = 1$ without the $\hbar^{(j+k)/2}$ factor. In `WeylAlgebra ℂ Unit`, `Papers.arxiv_2602_21538.canonical_pair_inhabited_nondegenerate` exhibits `(weylQ 2, weylP 2)` satisfying $\hbar = 2 > 0$, $[\hat{q}, \hat{p}] = 2i$, and self-adjointness under `weylStar`; at $(j, k) = (1, 0)$, `Papers.arxiv_2602_21538.weylOrderForced_hbar_two_ne_unit_formula` and `Papers.arxiv_2602_21538.weylOrderDistinct_hbar_two_ne_unit_normalOrder` refute the $\hbar = 1$ formulas when $\hbar = 2$. All main results (`weylOrderForced_eq_ladderSignProduct`, `weylOrderForced_eq_ladder_normalOrder`, `weylOrderDistinct_eq_normalOrder`, `weylOrderForced_eq_normalOrder`, `weylOrderDistinct_eq_normalOrder_of_ladder`, `weylQuantize_eq_normalOrder`, `map_weylQuantize_eq_normalOrder`, `weylOrderDistinct_eq_cahillGlauberNormalOrder`, and `weylOrderDistinct_eq_blasiakWeylNormalOrder`) are proved for arbitrary $0 < \hbar$ via `hCoeff`, alongside the exact $\hbar = 1$ theorems `*_unit`.
- **Permutation summand typo in the $j + k = 3$, $(u, v) = (1, 1)$ example** (`preprint_1.tex:275`, `arXiv:2602.21538v1`): in the explicit six-term expansion of $\sum_\sigma (2 s_{\sigma(1)} s_{\sigma(2)} + s_{\sigma(1)} s_{\sigma(3)} + 0 s_{\sigma(2)} s_{\sigma(3)})$, the $(1, 3, 2)$ summand prints $+(2 s_1 s_2 + s_1 s_2 + 0 s_3 s_2)$ instead of $+(2 s_1 s_3 + s_1 s_2 + 0 s_3 s_2)$ (while Eqs. (285)–(291) use the corrected term). `Papers.arxiv_2602_21538.etaPoly_three_one_one_sum_ne_typo` refutes the printed expression at `t = ![1, 1, -1]` (`-6 ≠ -2`), and `Papers.arxiv_2602_21538.sum_perm_aeval_etaPoly_three_one_one` proves the corrected identity.
- **Minor notational conventions** (`preprint_1.tex:113,218,262,394,396`, `arXiv:2602.21538v1`): Eq. (113) writes $A(q, p, t)$ on the left-hand side with time-independent coefficients $\mathcal{A}_{jk}$ (modeled as `MvPolynomial (Fin 2) ℂ` in `weylQuantize`); the prose at `preprint_1.tex:218` attributes Eqs. (211) and (214) to $x \mapsto -x$ whereas they follow from reciprocal/complementary degree symmetry $x \mapsto 1/x$ (`hCoeff_symm`, `hCoeff_odd_mid_eq_zero`); `preprint_1.tex:262` prints $\lambda_{klpq}$ for $\lambda_{jkpq}$ and uses $(p, q)$ for $(u, v)$ in Eqs. (160), (262)–(305), and (311)–(460); and Eqs. (394), (396) print lowercase $T = r + 1$ for $T = R + 1$ in the intermediate $p + q = 4$ sums (`zetaSum_case_four`).

## Module Map

| Module | Contents |
| :--- | :--- |
| [../arxiv-2602.21538.lean](Papers/arxiv_2602_21538/) | Root module re-exporting the entire formalization |
| [Defs.lean](Papers/arxiv_2602_21538/Defs.lean) | Ladder operators, Weyl/forced orderings, `etaPoly`, `lambdaCoeff`, `xiCoeff`, `zetaSum`, `hCoeff` |
| [WeylModel.lean](Papers/arxiv_2602_21538/WeylModel.lean) | Forced-ordering equivalence, `WeylAlgebra ℂ Unit` realization, `weylStar`, PBW independence, `ℏ = 2` counterexample |
| [Combinatorics.lean](Papers/arxiv_2602_21538/Combinatorics.lean) | Permutation sums of `etaPoly`, `j + k = 3` identities & typo counterexample, alternating Vandermonde convolution, `p + q = 0..5` cases |
| [MainTheorem.lean](Papers/arxiv_2602_21538/MainTheorem.lean) | Main normal-ordering theorems, PBW uniqueness, symmetry & self-adjointness, bivariate quantization |
| [AlternativeMethods.lean](Papers/arxiv_2602_21538/AlternativeMethods.lean) | Cahill–Glauber and Blasiak boson-string formulas and decompositions of `weylOrderDistinct` |
| [Consistency.lean](Papers/arxiv_2602_21538/Consistency.lean) | Equivalence of Cahill–Glauber and Blasiak expansions with `hCoeff` and the Main Theorem |
