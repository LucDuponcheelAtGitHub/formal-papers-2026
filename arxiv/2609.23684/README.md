# Two Legendre-Symbol Determinants of Sun and Bernoulli Numbers (`arXiv:2609.23684`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hang Liu, *"Two Legendre-symbol determinants of Sun and Bernoulli numbers"* (`arXiv:2609.23684`).

## Formalization Notes

**Paper**: Hang Liu, *"Two Legendre-symbol determinants of Sun and Bernoulli numbers"*, `arXiv:2609.23684` (2026).

None.

## Source & Attribution

- **Title**: *Two Legendre-symbol determinants of Sun and Bernoulli numbers*
- **Author(s)**: Hang Liu
- **Copyright**: Copyright © 2026 Hang Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.23684 (`arXiv:2609.23684v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

For a prime $p > 5$ and $n = (p - 1) / 2$, Zhi-Wei Sun introduced the $(p - 1)/2 \times (p - 1)/2$ Legendre-symbol determinants

$$
D_p^{\pm} := \det\left[(i \pm j)\left(\frac{i \pm j}{p}\right)\right]_{1 \le i, j \le n}.
$$

All numbered theorems, lemmas, and corollaries in Sections 1–4 of `arXiv:2609.23684` are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorem axioms:

- **Main congruences modulo $p$ (Theorem 1.1)**: explicit congruences for $D_p^+$ and $D_p^-$ modulo any prime $p > 5$ across all residue classes modulo $8$, expressed in terms of classical Bernoulli numbers `bernoulli` and the ideal class number `NumberField.classNumber (QuadraticAlgebra ℚ (Int.cast (-(p : ℤ))) 0)` of $\mathbb{Q}(\sqrt{-p})$, stated both as reduced-denominator rational congruences (`Rat.QModEq p`, certifying $p$-integrality of every rational term) and as equalities in `ZMod p`.
- **Symmetric power-sum determinant reduction (Theorem 2.1)**: exact factorization of $\det[(x_i + y_j)^{n+1}]_{1 \le i, j \le n}$ into Vandermonde products, binomial products, and the $2 \times 2$ elementary-symmetric determinant $\det C(x, y)$ over both the polynomial ring `MvPolynomial (Fin n ⊕ Fin n) ℚ` and arbitrary commutative $\mathbb{Q}$-algebras.
- **Scaling-factor congruence and Mordell's theorem (Lemma 2.5)**: proof under standard Lean axioms of Dirichlet's finite Legendre-symbol sum for $h(-p)$, oddness of $h(-p)$, Mordell's 1961 congruence $((p - 1)/2)! \equiv (-1)^{(h(-p) + 1)/2} \pmod{p}$ for primes $p > 3$ with $p \equiv 3 \pmod{4}$, and $P_n \equiv \varepsilon_p \pmod{p}$ for all primes $p > 3$.
- **Stirling-determinant reduction and Bernoulli matrix congruences (Corollary 2.9, and Lemma 3.1)**: reduction of $D_p^{\pm} \pmod{p}$ to the $2 \times 2$ unsigned Stirling determinants $\det A_p^{\pm}$, together with the formal power-series and von Staudt–Clausen evaluation of every entry of $A_p^+$ and $A_p^-$ modulo $p$ in terms of $B_k$ and $B_k(1/2)$.

**Scope boundary on external computation**: In the introductory discussion following Theorem 1.1, the paper cites Andreas Reinhart's external computational counterexample $p = 331914313984493$ (`arXiv:2410.21864v3`) to the Ankeny–Artin–Chowla conjecture, for which $p \equiv 5 \pmod{8}$ and $p \mid B_{(p-1)/2}$, deducing $D_p^{\pm} \equiv 0 \pmod{p}$. Here we prove the exact algebraic implication `dvd_sunDetPlus_and_sunDetMinus_of_qModEq_bernoulli_zero` showing that for every prime $p > 5$ with $p \equiv 1 \pmod{4}$, if $B_{(p-1)/2} \equiv 0 \pmod{p}$ then $p \mid D_p^+$ and $p \mid D_p^-$; Reinhart's large-scale computer verification at $p = 331914313984493$ itself is external to this formalization.

## Section-to-Module Mapping

| Paper Section & Result | Lean Module | Key Declarations (`Papers.arxiv_2609_23684`) |
|:--- |:--- |:--- |
| Section 1: Definitions of $D_p^{\pm}$, Theorem 1.1, and divisibility consequence for $p \equiv 1 \pmod{4}$ | `Papers/arxiv_2609_23684/MainTheorem.lean` | `sunMatrixPlus`, `sunDetPlus`, `sunMatrixMinus`, `sunDetMinus`, `sunDetPlus_eq_det_icc`, `sunDetMinus_eq_det_icc`, `sunDetPlus_qModEq`, `sunDetMinus_qModEq`, `sunDetPlus_cast_zmod`, `sunDetMinus_cast_zmod`, `sunDetPlus_qModEq_of_mod_eight_eq_one`, `sunDetPlus_qModEq_of_mod_eight_eq_five`, `sunDetPlus_qModEq_of_mod_four_eq_three`, `sunDetMinus_qModEq_of_mod_eight_eq_one`, `sunDetMinus_qModEq_of_mod_eight_eq_three`, `sunDetMinus_qModEq_of_mod_eight_eq_five`, `sunDetMinus_qModEq_of_mod_eight_eq_seven`, `dvd_sunDetPlus_and_sunDetMinus_of_qModEq_bernoulli_zero` |
| Section 2: Theorem 2.1 and $(1, \dots, n)$ / $(-1, \dots, -n)$ specializations | `Papers/arxiv_2609_23684/SymmetricDeterminant.lean` | `evalEsymmInt`, `vandermondeProd`, `cMatrix`, `det_add_pow`, `det_add_pow_mvPolynomial`, `vandermondeProd_succ`, `evalEsymmInt_succ_eq_stirlingFirst`, `det_add_pow_succ`, `det_add_pow_sub_succ` |
| Section 2: Lemma 2.5 and Mordell's half-factorial congruence | `Papers/arxiv_2609_23684/ScalingFactor.lean` | `scalingFactor`, `epsilonSign`, `dirichlet_imagQuad_weighted_sum`, `dirichlet_imagQuad_half_sum`, `odd_classNumber_imagQuad_of_mod_four_eq_three`, `mordell_half_factorial_modEq`, `scalingFactor_modEq_epsilonSign` |
| Section 2: Corollary 2.9 | `Papers/arxiv_2609_23684/MainTheorem.lean` | `sunDetPlus_qModEq_stirling`, `sunDetMinus_qModEq_stirling`, `sunDetPlus_cast_zmod_eq_stirling`, `sunDetMinus_cast_zmod_eq_stirling` |
| Section 3: Matrices $A_p^{\pm}$, higher-order Bernoulli / Stirling identity, von Staudt–Clausen $p$-integrality, and Lemma 3.1 | `Papers/arxiv_2609_23684/BernoulliMatrix.lean`, `Papers/arxiv_2609_23684/BernoulliMatrixCongruence.lean` | `stirlingFirstInt`, `stirlingMatrixPlus`, `stirlingMatrixMinus`, `bernoulliMatrixPlus`, `bernoulliMatrixMinus`, `bernoulli_eval_one_half`, `isModIntegral_bernoulli_of_le_half_succ`, `stirlingFirst_eq_signed_choose_mul_higherOrderBernoulli`, `stirlingMatrixPlus_qModEq`, `stirlingMatrixMinus_qModEq`, `stirlingMatrixPlus_map_zmod`, `stirlingMatrixMinus_map_zmod` |
| Section 4: Proof of Theorem 1.1, residue-class benchmarks ($p = 7, 11, 13, 17$), and $p = 5$ sharpness | `Papers/arxiv_2609_23684/MainTheorem.lean` | `sunDet_seven_benchmark`, `sunDet_eleven_benchmark`, `sunDet_thirteen_benchmark`, `sunDet_seventeen_benchmark`, `not_sunDetPlus_qModEq_five` |
| Paper umbrella | `Papers/arxiv_2609_23684.lean` | Re-exports all paper modules |
