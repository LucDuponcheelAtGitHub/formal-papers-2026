# On a Conjecture on Romanoff Type Sumsets (`arXiv:2606.06118v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Yuchen Ding, Liangxun Li
- **Title**: *On a conjecture on Romanoff type sumsets*
- **Source**: `arXiv:2606.06118v2` (`Ding-Li.tex`)
- **Primary Lean Namespace**: `Papers.arxiv_2606_06118`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Source & Attribution

- **Title**: *On a conjecture on Romanoff type sumsets*
- **Author(s)**: Yuchen Ding, Liangxun Li
- **Copyright**: Copyright © 2026 Yuchen Ding, Liangxun Li (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2606.06118> (`arXiv:2606.06118v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This package formalizes all definitions, conjectures, lemmas, theorems, and corollaries of Ding and
Li (`arXiv:2606.06118v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Conditional Main Results (Section 1 & Section 2)**: Assuming the weak uniform
  Hardy–Littlewood conjecture (`WeakUniformHardyLittlewoodConjecture`, Conjecture 1.2), for any
  integer $t \ge 1$ and real exponents $r_1, \dots, r_t \ge 1$ satisfying
  $r_1^{-1} + \cdots + r_t^{-1} \ge 1$, the twin Romanoff-type sumset
  $\mathcal{R}_{\mathcal{A}} \cap (\mathcal{R}_{\mathcal{A}} + 2)$ has positive lower asymptotic
  density (`lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL`, Theorem 1.1). As a
  corollary, `WeakUniformHardyLittlewoodConjecture` implies Chen's conjecture
  (`ChenRomanoffConjecture`, Conjecture 1.1; `chenRomanoffConjecture_of_weakUniformHL`).
- **Unconditional $k$-th Moment Bound (Section 2 & Section 3)**: For every integer $k \ge 1$, real
  exponents $r_1, \dots, r_t \ge 1$ with $r_1^{-1} + \cdots + r_t^{-1} \ge 1$, and sufficiently
  large $x$, $\sum_{n \le x} f_{\mathcal{A}}(n)^k \ll x (\log x)^{k(r_1^{-1} + \cdots + r_t^{-1} - 1)}$
  (`sum_romanoffRepCount_pow_le`, Theorem 2.2), proved unconditionally together with Lemmas 2.1 and
  3.2–3.7.

## Formalization Notes

During formalization, two implicit non-degeneracy / domain hypotheses in intermediate lemmas of
the preprint were made explicit so that the statements hold as written in Lean:

- **Lemma 2.1 (`romanoffExpCount_ge_rpow_log` in `Defs.lean`)**: The preprint states the lower bound
  $\mathcal{A}(x) \gg (\log x)^{1/r_1 + \cdots + 1/r_t}$ for arbitrary positive real numbers
  $r_1, \dots, r_t > 0$. When $0 < r_i < 1$, however, this bound does not hold (for example, for
  $t = 1$ and $r_1 = 1/2$, the powers $2^{\lfloor m^{1/2} \rfloor} \le x$ take at most
  $O(\log x) = o((\log x)^2)$ distinct values; see `not_romanoffExpCount_ge_rpow_log_half`), and
  $t \ge 1$ is also needed (`not_romanoffExpCount_ge_rpow_log_of_zero`). The formalized theorem
  `romanoffExpCount_ge_rpow_log` explicitly includes the Section 1 standing assumptions `1 ≤ t` and
  `∀ i, 1 ≤ r i`, which cover the exact regime used in Theorem 1.1.
- **Lemma 3.2 (`primeLinearFormsCount_le_eulerProd_mul_div_log` in `LinearFormSieveBound.lean`)**:
  The preprint statement of the linear-form sieve bound (citing Halberstam–Richert, Theorem 2.4)
  omits the standard non-degeneracy condition $b_i \neq 0$ (without $b_i \neq 0$, Mathlib's
  totalized `Nat.primeFactors 0 = ∅` collapses $\prod_{p \mid b_1 \cdots b_g} (1 - 1/p)^{-1}$ to
  $1$, e.g., when $g = 1, q_0 = 1, b_0 = 0$; see
  `not_primeLinearFormsCount_le_eulerProd_of_b_eq_zero`). The formalized theorem restores
  `∀ i, b i ≠ 0` while omitting any coprimality assumption $\gcd(q_i, b_i) = 1$, proving the
  non-coprime case directly (where at most one prime $p$ can make $q_i p + b_i$ prime).
- **Lemma 3.4 (`AProcessBound.lean`, `ExponentPairBound.lean`)**: Lemma 3.4 is proved in full
  exponent-pair generality (`fractPowerCongruenceCount_le_of_exponentPair` and
  `twoPowRpowCongruenceMax_le_of_exponentPair`) for any derivative-scale exponent pair
  `IsDerivScaleExponentPair κ lam` (which extends `CircleMethod.IsExponentPair κ lam`—whose
  `HasMonomialSmoothScale` restricts to $s > 0$, whereas Lemma 3.4 applies to $m^{r_1}$ with
  $r_1 > 1$, i.e., $s = 1 - r_1 < 0$—and embeds into it via
  `IsDerivScaleExponentPair.to_isExponentPair`), with exact exponents and no $+\varepsilon$ loss.
  The $A$-process closure `IsDerivScaleExponentPair.aProcess` supplies the concrete $q$-fold
  Weyl–van der Corput $A^q B$-process family `isDerivScaleExponentPair_aProcess_pow` with
  exponents $\bigl(1/(4 \cdot 2^q - 2),\, 1 - (q + 1)/(4 \cdot 2^q - 2)\bigr)$, yielding the
  specializations `fractPowerCongruenceCount_le_of_aProcess` and
  `twoPowRpowCongruenceMax_le_of_aProcess` used at $q = \lfloor r_1 \rfloor + 1$ in Lemma 3.5.

## Module Map

| Source Reference (`Ding-Li.tex`) | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 1 (Equations (1.1)–(1.2), Conjectures 1.1–1.2), Section 2 (Lemma 2.1), Section 3 (Equation (3.20), Problem 1) | [Defs.lean](Papers/arxiv_2606_06118/Defs.lean) | `romanoffExpSet`, `romanoffExpCount`, `romanoffSumset`, `romanoffTwinSet`, `romanoffRepCount`, `ChenRomanoffConjecture`, `WeakUniformHardyLittlewoodConjecture`, `UnconditionalRomanoffTwinLogDivProblem`, `romanoffExpCount_ge_rpow_log`, `romanoffExpCount_le_rpow_log`, `not_romanoffExpCount_ge_rpow_log_of_zero`, `not_romanoffExpCount_ge_rpow_log_half` |
| Section 1–2 (Theorem 1.1, Corollary) | [Main.lean](Papers/arxiv_2606_06118/Main.lean) | `lowerAsymptoticDensity_romanoffTwinSet_pos_of_weakUniformHL`, `chenRomanoffConjecture_of_weakUniformHL` |
| Section 2–3 (Theorem 2.2) | [Moments.lean](Papers/arxiv_2606_06118/Moments.lean) | `sum_romanoffRepCount_pow_le` |
| Section 3 (Lemma 3.2, Halberstam–Richert Theorem 2.4) | [LinearFormSieveBound.lean](Papers/arxiv_2606_06118/LinearFormSieveBound.lean) | `primeLinearFormsCount_le_eulerProd_mul_div_log`, `not_primeLinearFormsCount_le_eulerProd_of_b_eq_zero` |
| Section 3 (Equations (3.29)–(3.33)) | [SieveBound.lean](Papers/arxiv_2606_06118/SieveBound.lean) | `orderedTuplePrimeShiftCount_le_sum_eulerProd` |
| Section 3 (Multi-divisor function $\tau_k$ and Euler-product bounds) | [MultiDivisor.lean](Papers/arxiv_2606_06118/MultiDivisor.lean) | `multiDivisorCount`, `multWeight`, `sum_multiDivisorCount_div_le_harmonic_pow`, `prod_le_inv_card_mul_sum_pow` |
| Section 3 (Lemma 3.3, multiplicative order of $2 \bmod d$) | [ErdosTuranOrder.lean](Papers/arxiv_2606_06118/ErdosTuranOrder.lean) | `ordTwo`, `erdosTuranOrderTerm`, `sum_squarefree_dvd_le_prod`, `summable_erdosTuranOrderTerm` |
| Section 3 (Derivative-scale exponent pairs and $q$-fold $A$-process) | [AProcessBound.lean](Papers/arxiv_2606_06118/AProcessBound.lean) | `HasSmoothDerivScaleAt`, `IsDerivScaleExponentPair`, `IsDerivScaleExponentPair.aProcess`, `isDerivScaleExponentPair_aProcess_pow`, `IsDerivScaleExponentPair.to_isExponentPair`, `norm_sum_stdExp_le_aProcess` |
| Section 3 (Lemma 3.4) | [ExponentPairBound.lean](Papers/arxiv_2606_06118/ExponentPairBound.lean) | `twoPowRpowCongruenceCount`, `twoPowRpowCongruenceMax`, `fractPowerCongruenceCount_le_of_exponentPair`, `twoPowRpowCongruenceMax_le_of_exponentPair`, `twoPowRpowCongruenceMax_le_of_aProcess` |
| Section 3 (Lemma 3.5) | [NonIntMomentSum.lean](Papers/arxiv_2606_06118/NonIntMomentSum.lean) | `oddSmoothSquarefree`, `sum_twoPowRpowCongruenceMax_le` |
| Section 3 (Lemma 3.6, Lemma 3.7) | [PowerCongruence.lean](Papers/arxiv_2606_06118/PowerCongruence.lean) | `powerCongruenceCount`, `powerCongruenceCount_le_of_pow_le`, `powerCongruenceCount_le_one_of_le`, `twoPowPolyCongruenceMax`, `sum_twoPowPolyCongruenceMax_le` |
