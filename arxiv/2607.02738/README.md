# Formalization of *"$(a,a)$-Carmichael numbers and greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (`Papers.arxiv_2607_02738`) of all definitions, constructions, lemmas,
propositions, theorems, and corollaries from Thomas Wright, *"$(a,a)$-Carmichael numbers and
greatest common divisors of $p-a$"* (`arXiv:2607.02738v2`).

## Source & Attribution

- **Title**: *$(a,a)$-Carmichael numbers and greatest common divisors of $p-a$*
- **Author(s)**: Thomas Wright
- **Copyright**: Copyright © 2026 Thomas Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.02738 (`arXiv:2607.02738v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes)
  are an AI-generated mathematical formalization adapted from the source preprint. No endorsement
  by or affiliation with the original authors or copyright holders is implied.

## Scope and Conditional Hypotheses

- **Explicit conjecture hypotheses (not kernel axioms)**: Theorems 1, 3, and 4 and the
  non-degenerate construction lemmas (Lemmas 1–2 and 4–9) take Heath-Brown's least-prime
  conjecture for arithmetic progressions explicitly as a hypothesis parameter: Conjecture 2
  (Eq. (1); `Nat.HeathBrownLeastPrimeAPConjecture` from
  `PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture`, equivalently the
  finite-threshold integer-residue form `HeathBrownWeakBoundAt A l₀` in `Defs.lean`). Theorem 1
  variants assuming `Nat.HeathBrownLeastPrimeAPConjectureStrong` and Conjecture 1
  (`HeathBrownConjectureOne`) are also proved.
- **Unconditional results**: Korselt's Criterion (`korselt_criterion`,
  `fermatCongruence_iff_isCarmichael`), Theorem 2 (`theorem_2_van_emde_boas_kruyswijk`, wrapping
  `ZMod.units_davenportConstant_le`, `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`,
  and `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets` from
  `PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas`), Lemma 3 (`carmichael_modulusL_mul_dvd`,
  `eventually_carmichael_modulusL_mul_le`), the shifted-GCD identities, and the complete degenerate
  `a = 0` lower bound (`fixedGcdCarmichaelCount_zero_lower_bound`,
  `fixedGcdCarmichaelCount_zero_shift_lower_bound`) hold unconditionally under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- **Standing hypotheses & non-vacuity**: As established in `fixedGcdCarmichaelCount_zero_eq_zero`,
  `C₀(X, a) = 0` identically, so `1 ≤ ν` is a standing requirement alongside `IsCoprime a (ν : ℤ)`
  and `OppositeParity a ν`. Explicit witnesses
  `standing_hypotheses_nonvacuous_{one_two,neg_one_four,neg_three_two,two_three,zero_one}` certify
  joint non-vacuity across positive, negative, odd, even, and zero shifts.
- **Source discrepancies repaired**: Five proof/hypothesis discrepancies in the compiled source
  (`v1` and unchanged mathematically in `v2`) are documented with formal counterexamples and
  repaired proofs in [Formalization Notes](#formalization-notes); every theorem, lemma, and
  corollary in the paper is formalized cleanly under standard Lean axioms.

## Module Structure

Root export module: [Papers/arxiv_2607_02738.lean](Papers/arxiv_2607_02738/)
(`Papers.arxiv_2607_02738`).

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_02738/Defs.lean) | `IsAACarmichael`, `IsABCarmichael`, Korselt's Criterion (`korselt_criterion`), `shiftedPrimeGcd`, counting functions `carmichaelCount` / `fixedGcdCarmichaelCount` / `classicalCarmichaelCount`, `OppositeParity`, `iterLogRatio`, `HeathBrownWeakBoundAt`, unconditional `a = 0` proof via `n = 2p`, concrete benchmarks (`561`, `399`, `165`, `1595`). |
| [SmoothModuli.lean](Papers/arxiv_2607_02738/SmoothModuli.lean) | Dyadic primes `dyadicPrimes` / `dyadicPrimeProd` ($J$), `smoothDivisors`, `smoothPrimeSet` ($\mathcal{R}_j$), `chosenShift` ($j_0$), `primeSetQ₁` / `primeSetQ₂` ($\mathcal{Q}_1, \mathcal{Q}_2$), coprime moduli `modulusL₁` / `modulusL₂` ($L_1, L_2$), PNT dyadic bounds, and Lemmas 1–3. |
| [ShiftedPools.lean](Papers/arxiv_2607_02738/ShiftedPools.lean) | Fixed-omega divisor family `fixedOmegaDivisors`, shifted prime pool `shiftedPrimePool`, `a = 0` emptiness counterexample, Section 6 non-coprime congruence counterexample (`not_isCoprime_shifted_modulus_witness`), asymptotic prime bounds, and CRT-assisted pigeonhole lower bound `eventually_exists_k_card_shiftedPrimePool_ge`. |
| [PrimePools.lean](Papers/arxiv_2607_02738/PrimePools.lean) | Paper pools `primePool₁` / `primePool₂` / `primeSetP₁` / `primeSetP₂`, Section 7/8 coprime-to-`a` pools `constructedPrimeSetP₁` / `constructedPrimeSetP₂`, Lemmas 4–5, exact identity `(p₁ - a, p₂ - a) = ν` (Lemma 6), and element bounds. |
| [AuxiliaryPrime.lean](Papers/arxiv_2607_02738/AuxiliaryPrime.lean) | Section 7 `baseModulus` ($M = L_1 L_2 k_1 k_2 \nu$), `constructedPrimeP` ($P > a$), `constructedK₃` ($k_3 \ge 1$), coprimality `isCoprime_shift_baseModulus`, Lemma 7 (`eventually_constructedPrimeP_spec`), and Section 7 counterexamples. |
| [MainTheorem.lean](Papers/arxiv_2607_02738/MainTheorem.lean) | Full modulus `fullModulus` ($M' = L_1 L_2 k_1 k_2 k_3 \nu$), factor families `carmichaelFactorFamily` ($F_i(z, X)$), `a = 0` emptiness witness, Theorem 2 (`theorem_2_van_emde_boas_kruyswijk`), cyclic sharpness witness `not_units_davenportConstant_three_lt`, Lemma 8 (`eventually_davenportConstant_fullModulus_lt_exp`), and Lemma 9. |
| [CarmichaelProducts.lean](Papers/arxiv_2607_02738/CarmichaelProducts.lean) | Carmichael products `P * n₁ * n₂` (`isAACarmichael_mul_of_mem_carmichaelFactorFamily`), injectivity (`injOn_mul_carmichaelFactorFamily`), target threshold `targetThresholdXReal` / `targetThresholdX` ($X(z)$), Section 8 log lookup table, bound on `P`, and Theorem 4 line-608 counterexample (`targetThresholdX_diff_gt_of_three_le`). |
| [IntervalInterpolation.lean](Papers/arxiv_2607_02738/IntervalInterpolation.lean) | Uniform interpolation `eventually_fixedGcdCarmichaelCount_interval_ge` across `[X(y), X(y + 1)]` without using the refuted line-608 inequality. |
| [AsymptoticTheorem.lean](Papers/arxiv_2607_02738/AsymptoticTheorem.lean) | Theorem 3 (`theorem_3_fixedGcdCarmichaelCount_targetThresholdX`), Theorem 4 (`theorem_4_fixedGcdCarmichaelCount`, `theorem_4_fixedGcdCarmichaelCount_nonint`), Conjecture 1 (`HeathBrownConjectureOne`) bridges, Theorem 1 (`main_theorem_fixedGcdCarmichaelCount`), `carmichaelCount_lower_bound`, `classicalCarmichaelCount_lower_bound`, and non-vacuity witnesses. |

### Reusable `PaperLib` Prerequisites

- `PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas`: Davenport constant
  `CommGroup.davenportConstant`, unit Davenport constant bounds `ZMod.units_davenportConstant_le`
  and `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient` (Theorem 2), sharpness equality
  `ZMod.units_davenportConstant_three_eq`, and bounded product-one subsequence counting
  `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets`.
- `PaperLib.NumberTheory.ExplicitPrimeBounds.HeathBrownConjecture`:
  `Nat.HeathBrownLeastPrimeAPConjecture` (Conjecture 2, Eq. (1)) and
  `Nat.HeathBrownLeastPrimeAPConjectureStrong`.

## Correspondence with Source Paper

Line numbers refer to `aa_carm_with_fixed_GCD_7_final_copy.tex`
(`arXiv:2607.02738v2`):

| Source Result | Location | Formalized Declaration(s) |
| :--- | :--- | :--- |
| `(a, a)`-Carmichael def & `K`, `C_ν(X, a)` | Abstract & §1 (L75–189) | `IsAACarmichael`, `shiftedPrimeGcd`, `fixedGcdCarmichaelCount`, `carmichaelCount`, `OppositeParity`, `iterLogRatio` |
| Korselt's Criterion | §1 (L103) | `korselt_criterion`, `fermatCongruence_iff_isCarmichael`, `isAACarmichael_one_iff_isCarmichael` |
| Conjecture 1 & Conjecture 2 (Eq. (1)) | §1 (L155–161) | `HeathBrownConjectureOne`, `Nat.HeathBrownLeastPrimeAPConjecture`, `Nat.HeathBrownLeastPrimeAPConjectureStrong`, `HeathBrownWeakBoundAt`, `heathBrownWeakBoundAt_iff_nat` |
| Theorem 1 & `C(X, a)`, `C(X)` | §1 (L175–178) | `main_theorem_fixedGcdCarmichaelCount` (+ `_of_leastPrimeAPStrong`, `_of_conjectureOne`), `carmichaelCount_lower_bound`, `classicalCarmichaelCount_lower_bound` |
| Lemma 1 | §4 (L299–310) | `qbound_of_mem_smoothPrimeSet`, `qbound_primeSetQ₁`, `qbound_primeSetQ₂` |
| Lemma 2 & Eq. (5) | §4 (L312–324) | `log_modulusL₁_le`, `log_modulusL₂_le`, `modulusL_le_exp_asymptotic`, `eventually_log_modulusL_le` |
| Lemma 3 | §4 (L327–334) | `carmichael_modulusL_mul_dvd`, `eventually_carmichael_modulusL_mul_le` |
| Lemma 4 | §5 (L366–394) | `eventually_card_primeSetP₁_ge`, `eventually_card_constructedPrimeSetP₁_ge` |
| Lemma 5 | §6 (L405–443) | `eventually_card_primeSetP₂_ge`, `eventually_card_constructedPrimeSetP₂_ge` |
| Lemma 6 | §6 (L446–452) | `gcd_sub_eq_of_mem_primeSetP`, `gcd_sub_eq_of_mem_constructedPrimeSetP` |
| Lemma 7 (bound on `P`) | §7 (L464–477) | `eventually_constructedPrimeP_spec`, `eventually_constructedPrimeP_le_targetThresholdX_inv_log` |
| Theorem 2 | §8 (L482–486) | `theorem_2_van_emde_boas_kruyswijk` (`ZMod.units_davenportConstant_le`, `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`, `CommGroup.choose_div_choose_le_card_oneProdSubseqFinsets`), `not_units_davenportConstant_three_lt` |
| Lemma 8 | §8 (L488–498) | `eventually_davenportConstant_fullModulus_lt_exp` |
| Lemma 9 | §8 (L508–549) | `eventually_card_carmichaelFactorFamily_ge`, `pow_div_le_card_carmichaelFactorFamily` |
| Threshold `X(z)` (Eq. (13)) & log table | §8 (L552–570) | `targetThresholdX`, `targetThresholdXReal`, `targetThresholdX_lookup_table` |
| Theorem 3 (integer `z` bound at `X(z)`) | §8 (L573–599) | `eventually_fixedGcdCarmichaelCount_targetThresholdX_ge`, `theorem_3_fixedGcdCarmichaelCount_targetThresholdX` |
| Theorem 4 (real `X₀` / non-integer `z`) | §8 (L602–625) | `theorem_4_fixedGcdCarmichaelCount`, `theorem_4_fixedGcdCarmichaelCount_nonint`, `eventually_fixedGcdCarmichaelCount_interval_ge` |

## Formalization Notes

All references below are to `aa_carm_with_fixed_GCD_7_final_copy.tex`
(`arXiv:2607.02738v2`; verified mathematically identical to `v1`,
`aa_carm_with_fixed_GCD_5_final_copy.tex`, with copy-editing only). Every discrepancy listed here
persists in `v2` and is resolved and repaired within the formalization under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); no result from the paper is omitted.

### 1. Missing `a ≠ 0` Restriction in Lemma 4, Lemma 5, and Lemma 9

- **Location**:
  - `aa_carm_with_fixed_GCD_7_final_copy.tex:366-369` (Section 5, Lemma 4)
  - `aa_carm_with_fixed_GCD_7_final_copy.tex:405-409` (Section 6, Lemma 5)
  - `aa_carm_with_fixed_GCD_7_final_copy.tex:508-515` (Section 8, Lemma 9)
- **Issue**: When $a = 0$, every element $p \in \mathcal{P}_k(L, z)$ satisfies $p = d k \nu$ with
  $d \mid L$ and $\omega(d) = z$. For $z \ge 2$, $d$ has at least two distinct prime factors, so
  $d k \nu$ is composite; hence the prime pools $\mathcal{P}_{k_1}, \mathcal{P}_{k_2}$ and the
  product families $F_1(z, X_1), F_2(z, X_2)$ are identically empty.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2607_02738.shiftedPrimePool_zero_eq_empty` (`ShiftedPools.lean`)
  - `Papers.arxiv_2607_02738.primeSetP₁_zero_eq_empty` and
    `Papers.arxiv_2607_02738.primeSetP₂_zero_eq_empty` (`PrimePools.lean`)
  - `Papers.arxiv_2607_02738.carmichaelFactorFamily_zero_eq_empty` (`MainTheorem.lean`)
- **Formal repair**: Lemmas 4, 5, and 9 explicitly require `ha : a ≠ 0`
  (`eventually_card_primeSetP₁_ge`, `eventually_card_primeSetP₂_ge`,
  `eventually_card_carmichaelFactorFamily_ge`). The $a = 0$ case of Theorems 1, 3, and 4 holds
  unconditionally (without Heath-Brown's conjecture) because $\gcd(0, \nu) = 1$ forces $\nu = 1$
  and $n = 2 p$ is a $(0, 0)$-Carmichael number with $K = 1$ for every odd prime $p \ge 3$
  (`eq_one_of_isCoprime_zero_left`, `isAACarmichael_zero_two_mul_prime`,
  `shiftedPrimeGcd_zero_two_mul_prime`, `fixedGcdCarmichaelCount_zero_lower_bound`,
  `fixedGcdCarmichaelCount_zero_shift_lower_bound` in `Defs.lean`).

### 2. Non-Coprime Congruence Modulus in the Proof of Lemma 5

- **Location**: `aa_carm_with_fixed_GCD_7_final_copy.tex:414-420` (Section 6, proof of Lemma 5).
- **Issue**: To ensure $(k_1, p_2 - a) = 1$, the paper imposes the congruence
  $p \equiv a + d_2 \nu \pmod{d_2 \nu^2 k_1}$ and treats $(a + d_2 \nu, d_2 \nu^2 k_1) = 1$ as
  automatic. Whenever an odd prime $r \mid k_1$ divides $a + d_2 \nu$ (for example, $k_1 = 3$,
  $\nu = 2$, $a = 1$, and $d_2 = 7 \equiv 1 \pmod{3}$, giving $a + d_2 \nu = 15$ and
  $d_2 \nu^2 k_1 = 84$, both divisible by $3$), the residue and modulus share the factor $r$, so
  Conjecture 2 (`HeathBrownWeakBoundAt`) cannot be applied directly to $a + d_2 \nu
  \pmod{d_2 \nu^2 k_1}$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2607_02738.not_isCoprime_shifted_modulus_witness` (`ShiftedPools.lean`)
- **Formal repair**: In `eventually_exists_k_card_shiftedPrimePool_ge` (`ShiftedPools.lean`), the
  Chinese Remainder Theorem chooses a residue $c \pmod{m_0 K_{\mathrm{prev}}}$ avoiding
  $r \mid a + d_2 \nu c$ for every odd prime divisor $r \mid m_0 K_{\mathrm{prev}}$ (while keeping
  $c$ odd when $2 \nmid m_0 K_{\mathrm{prev}}$), ensuring $\gcd(a + d_2 \nu c, d_2 \nu^2 m_0
  K_{\mathrm{prev}}) = 1$ prior to applying Conjecture 2.

### 3. Missing Coprimality $\gcd(k_1 k_2, a) = 1$ and $P > a$ in Section 7 ("Bounding $P$")

- **Location**: `aa_carm_with_fixed_GCD_7_final_copy.tex:457-462` (Section 7).
- **Issue**: Section 7 selects $P$ as the smallest prime satisfying
  $P \equiv a \pmod{L_1 L_2 k_1 k_2 \nu}$ and writes $P = L_1 L_2 k_1 k_2 k_3 \nu + a$,
  implicitly requiring $\gcd(k_1 k_2, a) = 1$ and $k_3 \ge 1$ ($P > a$). Without these constraints:
  1. When $a = 3$, $\nu = 2$, and $3 \mid M = L_1 L_2 k_1 k_2 \nu$ (possible when $3 \mid k_1 k_2$),
     every $M k_3 + 3$ with $k_3 \ge 1$ is divisible by $3$ and strictly exceeds $3$, hence is
     never prime.
  2. When $a = 2$, $P = 2$ is literally the smallest positive prime satisfying
     $P \equiv 2 \pmod{M}$ for every modulus $M$, forcing $k_3 = (2 - 2)/M = 0$ and collapsing
     $M' = L_1 L_2 k_1 k_2 k_3 \nu = 0$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2607_02738.not_prime_mul_three_add_three` (`AuxiliaryPrime.lean`)
  - `Papers.arxiv_2607_02738.isLeast_prime_modEq_two` (`AuxiliaryPrime.lean`)
- **Formal repair**: `constructedCandidatesK₁` and `constructedCandidatesK₂` (`PrimePools.lean`)
  include `Nat.Coprime k a.natAbs` (yielding `isCoprime_shift_baseModulus` in
  `AuxiliaryPrime.lean`), and `constructedPrimeP` is chosen as the least prime $P > a$ with
  $P \equiv a \pmod{M}$, ensuring $1 \le k_3$ (`eventually_constructedPrimeP_spec` in
  `AuxiliaryPrime.lean`).

### 4. Non-Strict Inequality in Theorem 2 for Cyclic $(\mathbb{Z}/L\mathbb{Z})^\times$

- **Location**: `aa_carm_with_fixed_GCD_7_final_copy.tex:482-486` (Section 8, Theorem 2, line 484).
- **Issue**: Line 484 asserts the strict inequality
  $s(L) < \lambda(L)\bigl(1 + \log(\phi(L)/\lambda(L))\bigr)$ for every $L$, where $s(L)$ is the
  Davenport constant of $(\mathbb{Z}/L\mathbb{Z})^\times$. However, whenever
  $(\mathbb{Z}/L\mathbb{Z})^\times$ is cyclic (for instance $L = 3$), we have
  $\lambda(L) = \phi(L)$ and $s(L) = \phi(L)$, so both sides equal $\lambda(L)$ and strict `$<$`
  fails. (Van Emde Boas and Kruyswijk proved the strict `$<$` inequality only when
  $(\mathbb{Z}/L\mathbb{Z})^\times$ is non-cyclic, i.e. $\lambda(L) < \phi(L)$, and the non-strict
  bound `≤` universally.)
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2607_02738.not_units_davenportConstant_three_lt` (`MainTheorem.lean`,
    via `ZMod.units_davenportConstant_three_eq` in `PaperLib.GroupTheory.FiniteAbelian.VanEmdeBoas`)
- **Formal repair**: `theorem_2_van_emde_boas_kruyswijk` (`MainTheorem.lean`) proves the
  universal non-strict bound `≤` for every `1 ≤ L` (`ZMod.units_davenportConstant_le`) and the
  strict `<` bound under `ArithmeticFunction.carmichael L < Nat.totient L`
  (`ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`); Lemma 8 only uses the universal
  `≤` bound.

### 5. False Step-Difference Bound $X(y + 1) - X(y) \le y^{y^2} X(y)$ in the Proof of Theorem 4

- **Location**: `aa_carm_with_fixed_GCD_7_final_copy.tex:608` (Section 8, proof of Theorem 4).
- **Issue**: Line 608 claims $X(y + 1) - X(y) \le \frac{d}{dy} X(y + 1) \le y^{y^2} X(y)$ for large
  $y$. Because $\log X(z) = 2 z^{z+1} (\log^2 z + 2 A \log\log z) + 2 z^{\log z} (\log^2 z + 2 A
  \log\log z)$ grows super-exponentially, passing from $y$ to $y + 1$ multiplies $\log X(y)$ by
  more than $3$, so $X(y + 1) / X(y) > \exp(4 y^4) > y^{y^2} + 1$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2607_02738.targetThresholdX_diff_gt_of_three_le` (`CarmichaelProducts.lean`)
    proves $(y : \mathbb{R}) ^ {y ^ 2} \cdot X(y) < X(y + 1) - X(y)$ for every $A \ge 0$ and
    every integer $y \ge 3$.
- **Formal repair**: Instead of reducing $X_0 \in [X(y), X(y + 1)]$ to $X(y)$ via $X(y + 1) - X(y)$,
  `IntervalInterpolation.lean` establishes `eventually_fixedGcdCarmichaelCount_interval_ge`
  uniformly for all $X_0 \in [X(y), X(y + 1)]$ by interpolating the subset-size parameter $t$ in
  `pow_div_le_card_carmichaelFactorFamily`. `AsymptoticTheorem.lean` then deduces both the literal
  non-integer statement (`theorem_4_fixedGcdCarmichaelCount_nonint`) and the general real-threshold
  statement (`theorem_4_fixedGcdCarmichaelCount`) without the false step-difference inequality.
