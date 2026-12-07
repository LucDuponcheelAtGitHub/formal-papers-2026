# A Weaker But Simpler Sieve Inequality (`arXiv:2607.05707`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of John B. Friedlander, *A weaker but simpler sieve inequality* (`arXiv:2607.05707`), complete and unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems.

## Source & Attribution

- **Title**: *A weaker but simpler sieve inequality*
- **Author(s)**: John B. Friedlander
- **Copyright**: Copyright © 2026 John B. Friedlander (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05707 (`arXiv:2607.05707v1`); DOI: https://doi.org/10.1093/qmath/haag038; Quarterly Journal of Mathematics (Rank #217)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Dependencies

- **Formalized source**: `atlett.tex` (`467` compiled lines).
- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Supporting library extensions**: `PaperLib.NumberTheory.Sieve.AdmissibleBetaSieve` proves the elementary Mertens sieve-dimension criterion (`Nat.isOneSidedSieveDimension_of_inv_one_sub_le`), the admissible Rosser–Iwaniec beta-sieve Fundamental Lemma for arbitrary $\beta > 1$ satisfying $\kappa \log((\beta + 1)/(\beta - 1)) \le 2 \log(9/7)$ and $s \ge \beta + 1$ (`Nat.abs_sum_divisors_betaSieveWeight_mul_sub_prod_le_of_admissible`), and the sufficient criterion $\kappa = 2, \beta \ge 8$ (`Nat.admissible_of_kappa_eq_two_of_eight_le`), building on `PaperLib.NumberTheory.Sieve.{BetaSieve,BetaSieveLemma,DualDensity,Basic,SelbergMultiplicative}` and `PaperLib.NumberTheory.EulerProduct.MeisselMertens`.

## Module Overview

- `Papers/arxiv_2607_05707.lean` — Top-level module re-exporting all formalization submodules.
- `Papers/arxiv_2607_05707/Defs.lean` — Sieve modulus $P(z)$ (`sievePrimes`, `sieveProd`), divisor-sum transforms $\theta_m$ (`divisorTheta`) and $\theta_\delta(\alpha)$ (`shiftedDivisorTheta`), quadratic forms $W$ (`sieveQuadraticW`) and $U$ (`sieveQuadraticU`) with $U \le W$, higher-order divisor functions $\tau_k$ (`tauK`, `SatisfiesDivisorBound`), and Selberg optimal weights and trial multiplicative functions (`selbergOptRho`, `selbergTrialF`, `selbergTrialFPrime`).
- `Papers/arxiv_2607_05707/SelbergIdentities.lean` — General Proposition `(2.10)` (`sum_mul_sq_sum_divisors_eq_prod_mul_sum_divisorTheta_sq`, `prop_selberg_general_identity`), Selberg's identity `(2.3)` (`sieveQuadraticU_eq_prod_mul_sum_divisorTheta_sq`, `sieveQuadraticU_sieveProd_eq`), the Remark identity for $W$ (`sieveQuadraticW_eq_prod_mul_sum_shiftedDivisorTheta_sq`), inequalities `(2.4)`–`(2.5)`, main-term and dual identities `(2.11)`–`(2.13)`, and Selberg $\Lambda^2$ combinatorial bounds `(2.6)`–`(2.9)`.
- `Papers/arxiv_2607_05707/QuadraticWExpansion.lean` — Appendix Möbius inversion, $\Phi(b)$ (`appendixPhi_eq`), quadratic expansion `(3.2)` (`sieveQuadraticW_eq_sieveV_sq_mul_sum_appendixPhiPair`) and Euler product `appendixPhiPair_eq_prod`, comparison $V \le V_0 V^2 \le e V$, and bound `(3.3)` (`sieveQuadraticW_le_appendix_bound`).
- `Papers/arxiv_2607_05707/SelbergLambdaBounds.lean` — Optimal $\Lambda^2$ weights (`selbergOptLambda`) satisfying `(1.1)` at $k = 3$, truncated denominator lower bound via Mertens' estimates, Selberg's quote $\sum_\delta \tau(\delta)^2 \theta_\delta / \varphi(\delta) = O(1)$ (`exists_sum_tau_sq_mul_divisorTheta_div_totient_le`), and the $\Lambda^2$ version of `(2.2)` (`exists_sieveQuadraticU_selbergOptLambda_le`).
- `Papers/arxiv_2607_05707/BetaSieveInequality.lean` — Appendix auxiliary densities (`appendixH`, `appendixG`, `selbergH`, `selbergG`), sign-constancy reduction (`sum_abs_divisorTheta_betaSieveWeight_mul_le`), corrected Appendix proof of *Opera de Cribro* Lemma 6.18 `(3.1)` (`lemma_6_18`, `lemma_6_18_sievePrimes`), and both proofs of Proposition `(2.2)` (`prop_betaSieve_sieveQuadraticU_le` via $U \le W$ and `prop_betaSieve_sieveQuadraticU_le_via_selberg_identity` via `(2.3)` and `(2.5)`).

## Paper Correspondence

| Source Item | Location (`atlett.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_05707.`) |
| :--- | :--- | :--- |
| Setup & `(1.1)` (`\|\lambda_d\| \le \tau_k(d)`) | §1, lines 96–112 | `sievePrimes`, `sieveProd`, `tauK`, `SatisfiesDivisorBound`, `betaSieveWeight_satisfiesDivisorBound` |
| Sum $W$ `(1.2)` & $U$ `(2.1)` | §1, lines 108–111; §2, lines 137–140 | `sieveQuadraticW`, `sieveQuadraticU`, `sieveQuadraticU_le_sieveQuadraticW` |
| Lemma 6.18 `(1.3)` / `(3.1)` | §1, lines 116–119; §4, lines 311–316 | `lemma_6_18`, `lemma_6_18_sievePrimes`, `sieveQuadraticW_betaSieveWeight_le` |
| Proposition `(2.2)` | §2, lines 147–156, 201–215 | `prop_betaSieve_sieveQuadraticU_le`, `prop_betaSieve_sieveQuadraticU_le_via_selberg_identity` |
| Selberg identity `(2.3)` | §2, lines 164–170 | `sieveQuadraticU_eq_prod_mul_sum_divisorTheta_sq`, `sieveQuadraticU_sieveProd_eq` |
| Remark identity for $W$ | §2, lines 191–196 | `sieveQuadraticW_eq_prod_mul_sum_shiftedDivisorTheta_sq`, `sieveQuadraticW_sieveProd_eq` |
| Inequalities `(2.4)` & `(2.5)` | §2, lines 206–212 | `divisorTheta_sq_le_tau_mul_abs`, `sum_divisorTheta_sq_div_totient_le` |
| $\Lambda^2$ bounds `(2.6)`–`(2.8)` | §2, lines 226–240 | `abs_lambdaSquared_le_three_pow_of_squarefree`, `lambdaSquared_satisfiesDivisorBound_three`, `divisorTheta_lambdaSquared_le_tau_sq`, `divisorTheta_lambdaSquared_sq_le` |
| Optimal $\Lambda^2$ weights `(2.9)` & Selberg $O(1)$ bound | §2, lines 243–257 | `selbergOptRho`, `abs_selbergOptRho_le_one`, `sum_mul_sq_selbergOptRho_eq_inv`, `selbergOptLambda`, `exists_sum_tau_sq_mul_divisorTheta_div_totient_le`, `exists_sieveQuadraticU_selbergOptLambda_le` |
| Proposition `(2.10)` | §3, lines 266–275 | `sum_mul_sq_sum_divisors_eq_prod_mul_sum_divisorTheta_sq`, `prop_selberg_general_identity` |
| Identities `(2.11)`, `(2.12)`, `(2.13)` | §3, lines 282–300 | `sum_divisors_lambdaSquared_div_eq`, `sum_divisors_div_eq_prod_mul_sum_divisorTheta_div`, `selberg_lambdaSquared_quadForm_eq_prod_mul_sum_divisorTheta`, `divisorTheta_lambdaSquared_eq_sq` |
| Appendix intermediate steps `(3.2)`–`(3.3)` | §4, lines 329–431 | `appendixPhi_eq`, `sieveQuadraticW_eq_sieveV_sq_mul_sum_appendixPhiPair`, `appendixPhiPair_eq_prod`, `sieveV0_mul_sieveV_sq_le_exp_one_mul_sieveV`, `appendixPsi_le`, `sieveQuadraticW_le_appendix_bound`, `sum_abs_divisorTheta_betaSieveWeight_mul_le`, `sum_divisorTheta_mul_eq_prod_mul_sum_dual` |

## Building & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2607_05707'
```

## Formalization Notes

All compiled mathematical statements, displayed identities, and inequalities in `atlett.tex` (Sections 1–4, equations `(1.1)`–`(1.3)`, `(2.1)`–`(2.13)`, `(3.1)`–`(3.3)`, Selberg's $\Lambda^2$ estimate, Proposition `(2.2)`, Proposition `(2.10)`, and Appendix Lemma 6.18) hold as stated and are formalized under standard Lean axioms.
