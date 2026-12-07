# On Consecutive Non-primitive Elements over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bidushi Sharma and Dhiren Kumar Basnet,
*On Consecutive Non-primitive Elements over Finite Fields*.

## Formalization Notes

The notes below record four mathematical discrepancies observed when formalizing Bidushi Sharma and Dhiren Kumar Basnet, *On Consecutive Non-primitive Elements over Finite Fields* ([arXiv:2608.27318v1](https://arxiv.org/abs/2608.27318v1), `main.tex`, submitted `2026-08-27`), together with Lean 4 counterexamples and sharp amended formulations.

---

### 1. Non-identity qualification when $q - 1$ is prime (Section 1, line 79)

- **Source text (`main.tex`, line 79)**:
  > "For even $q$, if $\theta_q = 1$ or $\theta_q = \frac{q-2}{q-1}$, which occurs only when $q = 2$ or $q - 1$ is prime, respectively, then every nonzero element of $\mathbb{F}_q^*$ is primitive."
- **Note**:
  In any field $\mathbb{F}_q$ with $q > 2$, the multiplicative identity $1 \in \mathbb{F}_q^\times$ has multiplicative order $1 < q - 1$ and is therefore nonzero yet non-primitive. Earlier in the same section (line 73), the paper states the intended qualification ("every non-identity element of $\mathbb{F}_q^*$ is primitive"); line 79 omits "non-identity". In particular, for $q = 4$, $q - 1 = 3$ is prime and $\theta_4 = \frac{2}{3} = \frac{4-2}{4-1}$, yet $1 \in \mathbb{F}_4^\times$ is non-primitive.
- **Lean counterexample** ([`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean)):
  `FiniteField.isNonPrimitive_four_one_counterexample` exhibits `F4 := GaloisField 2 2` satisfying `Fintype.card F4 = 4`, `totientRatio 4 = (4 - 2) / (4 - 1)`, `(4 - 1).Prime`, `(1 : F4) ≠ 0`, and `IsNonPrimitive (1 : F4)`.
- **Sharp amended theorem** ([`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean)):
  `FiniteField.isPrimitiveRoot_of_prime_sub_one` proves that when `(Fintype.card F - 1).Prime`, every nonzero non-identity element `x ≠ 0`, `x ≠ 1` is a primitive `(Fintype.card F - 1)`-th root of unity.

---

### 2. Parity hypothesis in the character-sum decomposition (Section 2, lines 103, 135, 149)

- **Source text (`main.tex`, lines 103, 135, 149)**:
  Line 103 opens Section 2 with:
  > "Let $q$ be an odd prime power, and let $\ell$ be a prime divisor of $q - 1$."
  Lines 135 and 149 then evaluate
  $$\#M_\ell(q)\,\ell^2 = q - 2 + C_1 + C_2 + C_3, \qquad C_2 = \sum_{j=1}^{\ell-1} \sum_{\beta \in \mathbb{F}_q \setminus \{0, 1\}} \chi^j(\beta + 1) = -(\ell - 1).$$
- **Note**:
  Both formulas rely on characteristic $2$ ($q$ even), where $1 + 1 = 0$, so removing $\beta \in \{0, 1\}$ from $\sum_{\beta \in \mathbb{F}_q} \chi^j(\beta + 1) = 0$ removes $\chi^j(1) = 1$ and $\chi^j(0) = 0$, yielding $C_2 = -(\ell - 1)$ and ensuring $\beta + 1 \ne 0$ for all $\beta \in \mathbb{F}_q \setminus \{0, 1\}$. When $q$ is odd, $2 \ne 0$ in $\mathbb{F}_q$, so removing $\beta \in \{0, 1\}$ drops $\chi^j(1) = 1$ and $\chi^j(2)$ instead, giving $C_2 = -(\ell - 1) - \sum_{j=1}^{\ell-1} \chi^j(2) \in \{-2(\ell - 1), -(\ell - 2)\}$, which is never $-(\ell - 1)$ for any prime $\ell \ge 2$; similarly, $\beta = -1 \in \mathbb{F}_q \setminus \{0, 1\}$ gives $\chi^0(\beta + 1) = \chi^0(0) = 0$ rather than $1$ in the $(i, j) = (0, 0)$ term of $\#M_\ell(q)\,\ell^2$. Notice that Theorem 2.1 (line 167) subsequently states "Let $q$ be an even prime power".
- **Lean counterexample** ([`CharacterSums.lean`](Papers/arxiv_2608_27318/CharacterSums.lean)):
  `FiniteField.section_two_odd_card_counterexample` constructs the quadratic character `χ : MulChar (ZMod 5) ℂ` of order `2` over `ZMod 5` (odd cardinality `5`, prime `2 ∣ 5 - 1`) and proves `sumC2 (ZMod 5) χ 2 = 0 ≠ -(2 - 1)` and `((ntlSet (ZMod 5) 2).card : ℂ) * 2 ^ 2 = 0 ≠ 5 - 2 + sumC1 + sumC2 + sumC3`.
- **Sharp amended theorems** ([`CharacterSums.lean`](Papers/arxiv_2608_27318/CharacterSums.lean)):
  Under `hq : Even (Fintype.card F)`, `FiniteField.sumC2_eq_of_even_card`, `FiniteField.card_ntlSet_mul_sq_eq`, `FiniteField.card_ntlSet_mul_sq_eq_sub`, `FiniteField.sumC3_eq_sum_jacobiSum`, and `FiniteField.norm_sumC3_le` establish the exact identities and Weil bound needed for Theorem 2.1.

---

### 3. Primality of $2^m + 1$ in the proof of Lemma 2.2 (Section 2, line 208)

- **Source text (`main.tex`, line 208)**:
  > "If $m$ is even, then $2^m + 1 > 3$ and is always a prime."
- **Note**:
  In the proof of Lemma 2.2 ($q = 2^{2m}$ with $m > 1$), when $m$ is even, $2^m + 1 > 3$ need not be prime (indeed, $2^m + 1$ can only be prime if $m$ is a power of $2$, and even Fermat numbers fail for $m \ge 32$). The smallest counterexample with even $m > 1$ is $m = 6$, where $2^6 + 1 = 65 = 5 \cdot 13$ is composite. What holds unconditionally—and suffices to show that $2^{2m} - 1 = (2^m - 1)(2^m + 1)$ has a prime divisor distinct from $3$—is that $3 \nmid 2^m + 1$ whenever $m$ is even, so $(2^m + 1)$ always contributes a prime factor $p \ne 3$.
- **Lean counterexample** ([`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean)):
  `FiniteField.lemma_two_two_fermat_composite_counterexample` proves `Even 6 ∧ 1 < 6 ∧ 3 < 2 ^ 6 + 1 ∧ ¬ Nat.Prime (2 ^ 6 + 1)`.
- **Sharp amended statements** ([`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean)):
  `FiniteField.lemma_two_two_three_not_dvd_two_pow_add_one` proves `¬ 3 ∣ 2 ^ m + 1` for every even `m`, `FiniteField.lemma_two_two_exists_prime_dvd_ne_three` proves `∃ p, p.Prime ∧ p ≠ 3 ∧ p ∣ 2 ^ (2 * m) - 1` for even `m > 1`, and `FiniteField.totientRatio_lt_two_thirds_of_even_gt_two` establishes `totientRatio (2 ^ k) < 2 / 3` for all even `k > 2`.

---

### 4. Index bound $m > 1$ omitting $k = 9$ in the proof of Lemma 2.3 (Section 2, line 272)

- **Source text (`main.tex`, line 272)**:
  > "By hypothesis, $k = 3(2m + 1)$ for some $m > 1$."
- **Note**:
  Lemma 2.3 assumes $k > 3$ is an odd multiple of $3$. The smallest admissible exponent is $k = 9 = 3(2 \cdot 1 + 1)$, which corresponds to $m = 1$ rather than $m > 1$ (and Table 2 at line 295 explicitly checks $q = 2^9$). The sharp parameterization is $m \ge 1$.
- **Lean counterexample** ([`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean)):
  `FiniteField.lemma_two_three_nine_m_gt_one_counterexample` proves `3 < 9 ∧ Odd 9 ∧ 3 ∣ 9 ∧ ¬ ∃ m : ℕ, 1 < m ∧ 9 = 3 * (2 * m + 1)`.
- **Sharp amended statement** ([`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean)):
  `FiniteField.exists_odd_mul_three_ge_one` proves `∃ m : ℕ, 1 ≤ m ∧ k = 3 * (2 * m + 1)` for all `3 < k` with `Odd k` and `3 ∣ k`, and `FiniteField.totientRatio_lt_six_sevenths_of_odd_mul_three` and `FiniteField.exists_isNTLPair_seven_of_odd_mul_three` handle all odd multiples `k > 3` of `3` including `k = 9`.

## Source & Attribution

- **Title**: *On Consecutive Non-primitive Elements over Finite Fields*
- **Authors**: Bidushi Sharma and Dhiren Kumar Basnet
- **Copyright**: Copyright © 2026 Bidushi Sharma and Dhiren Kumar Basnet (retained under the license).
- **Source**: [arXiv:2608.27318v1](https://arxiv.org/abs/2608.27318v1) (`arXiv:2608.27318v1`, submitted `2026-08-27`, updated `2026-08-28`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legalcode: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: In accordance with Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the underlying source paper is provided as-is, without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory and its modules (`Papers/arxiv-2608.27318.lean`, `Papers/arxiv-2608.27318/*.lean`, and `Papers/arxiv-2608.27318/README.md`) constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating and formalizing the mathematical definitions, tables, lemmas, remarks, and theorems into Lean 4.
- **Non-Endorsement Notice**: No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

This formalization covers all compiled definitions, arithmetic tables, remarks, lemmas, and main theorems in `main.tex` strictly before `\end{document}`, formalized in Lean 4 (`v4.36.0`) using Mathlib and TauCeti:

- Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- Where the compiled preprint contains statement or proof-step discrepancies (such as the parity hypothesis in Section 2's character-sum identities or the `1 ∈ 𝔽_4^\times` non-identity exception), the sharp amended theorems and concrete counterexamples are proved explicitly and documented in `## Formalization Notes`.

## Module Overview

- [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean): Euler's totient proportion `FiniteField.totientRatio`, Euler-product bounds, characterizations `θ_q = 1 ↔ q = 2`, `θ_q = (q - 2)/(q - 1) ↔ (q - 1).Prime`, `θ_q = 2/3 ↔ q = 4`, `θ_q = 6/7 ↔ q = 8`, `θ_q ≠ 8/9`, even-cardinality / characteristic-2 equivalences, non-primitive elements (`FiniteField.IsNonPrimitive`), consecutive non-primitive pairs (`FiniteField.IsNPPair`, `FiniteField.npPairFinset`), non-trivial `ℓ`-th powers (`FiniteField.IsNontrivialPow`, `FiniteField.IsNTLPair`, `FiniteField.ntlSet`), the implication `NTℓ → NP`, `RingEquiv` transport, and the `q = 4` non-identity counterexample.
- [`CharacterSums.lean`](Papers/arxiv_2608_27318/CharacterSums.lean): The non-trivial `ℓ`-th power indicator `FiniteField.powIndicator`, character sums `FiniteField.sumC1`, `FiniteField.sumC2`, and `FiniteField.sumC3`, the decomposition `#M_ℓ(q) ℓ^2 = q - 2 + C_1 + C_2 + C_3`, Jacobi-sum identification and Weil bound `‖C_3‖ ≤ (ℓ - 1)^2 √q`, the `q > 9ℓ^4` existence criterion (Theorem 2.1) with explicit thresholds for `ℓ ∈ {3, 5, 7, 11}`, and the odd-characteristic counterexample over `ZMod 5` at `ℓ = 2`.
- [`OrderTwo.lean`](Papers/arxiv_2608_27318/OrderTwo.lean): Odd-prime divisibility criteria for `2^k - 1`, least-prime-divisor characterizations at `3` and `7`, multiplicative orders `ord_p(2)` for all 22 odd primes `p ≤ 100` (`p ≠ 3, 7`), the lower bound `23 ≤ ℓ` when `k > 1` is odd with `3 ∤ k`, the four-prime Euler-product bound exceeding `8/9`, the inequality `9ℓ^4 < 2^k` under `θ_{2^k} < 8/9`, and arithmetic non-vacuity properties at `k = 8855`.
- [`SmallFields.lean`](Papers/arxiv_2608_27318/SmallFields.lean): Exclusions of NP and `NTℓ` pairs for `q = 4` and `q = 8`, classification of irreducible polynomials over `ZMod 2` of degree `≤ 4` and irreducibility criterion up to degree `9`, defining polynomials `poly16`, `poly64`, `poly256`, and `poly512`, the structure of `𝔽_{16}` (exact NP-pair count `2` and absence of `NT3` pairs), and explicit `NT3`/`NT7` pair witnesses for `q = 64`, `q = 256`, and `q = 512`.
- [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean): Case-split lemmas (Lemma 2.2, Lemma 2.3, Theorem 2.4), Section 2 Remark for `q ∈ {2, 4, 8}`, main theorems for `NTℓ` pairs (Theorem 1.2) and NP pairs (Theorem 1.1), formalization notes counterexamples and amended statements for Lemmas 2.2 and 2.3, and four intended-domain non-vacuity witnesses on `GaloisField 2 k`.
- [`../arxiv-2608.27318.lean`](Papers/arxiv_2608_27318/): Top-level umbrella module re-exporting the formalization.

## Source-to-Lean Correspondence

| Compiled Source Item | Location (`main.tex`) | Primary Lean Declaration(s) | Module |
|---|---|---|---|
| Definition of `θ_q`, `NP`, `NTℓ`, `M_ℓ(q)` | Sec. 1–2 (ll. 60–106) | `totientRatio`, `IsNonPrimitive`, `IsNPPair`, `IsNontrivialPow`, `IsNTLPair`, `ntlSet` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| Characteristic-2 pair symmetry (`≥ 2` pairs) | Sec. 1 (ll. 74–78) | `IsNPPair.swap_of_even_card`, `two_le_card_npPairFinset_of_nonempty` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| Prime `q - 1` primitive criterion (repaired) | Sec. 1 (ll. 73, 79) | `isPrimitiveRoot_of_prime_sub_one`, `isNonPrimitive_four_one_counterexample` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| Proportion bound for `θ_q < 2/3` | Sec. 1 (l. 79) | `two_mul_card_isNonPrimitive_gt_of_totientRatio_lt` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| Remark: `θ_q = 2/3`, `6/7`, `≠ 8/9` | Sec. 1 (ll. 92–94) | `totientRatio_eq_two_thirds_iff`, `totientRatio_eq_six_sevenths_iff`, `totientRatio_ne_eight_ninths` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| `NTℓ → NP` implication | Sec. 1 (l. 97) | `isNontrivialPow_imp_isNonPrimitive`, `isNTLPair_imp_isNPPair` | [`Defs.lean`](Papers/arxiv_2608_27318/Defs.lean) |
| Theorem 1.1 | Sec. 1 (ll. 83–89) | `exists_isNPPair_of_totientRatio_lt`, `exists_isNPPair_iff_ne_four_and_eight`, `two_le_card_npPairFinset_of_totientRatio_lt` | [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean) |
| Theorem 1.2 | Sec. 1 (ll. 99–101) | `exists_isNTLPair_of_totientRatio_lt`, `exists_isNTLPair_iff_ne_four_eight_sixteen` | [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean) |
| Character-sum decomposition & Weil bound | Sec. 2 (ll. 103–163) | `powIndicator_eq_ite`, `sumC1_eq`, `sumC2_eq_of_even_card`, `card_ntlSet_mul_sq_eq`, `norm_sumC3_le` | [`CharacterSums.lean`](Papers/arxiv_2608_27318/CharacterSums.lean) |
| Theorem 2.1 & `ℓ = 3,5,7,11` | Sec. 2 (ll. 166–178) | `ntlSet_nonempty_of_gt_nine_mul_pow_four`, `exists_isNTLPair_of_gt_nine_mul_pow_four`, `exists_isNTLPair_{three,five,seven,eleven}_of_card_gt` | [`CharacterSums.lean`](Papers/arxiv_2608_27318/CharacterSums.lean) |
| Section 2 Remark (`ℓ = 3`, `ℓ = 7` criteria) | Sec. 2 (ll. 179–185) | `isLeast_prime_dvd_two_pow_sub_one_three_iff`, `isLeast_prime_dvd_two_pow_sub_one_seven_iff` | [`OrderTwo.lean`](Papers/arxiv_2608_27318/OrderTwo.lean) |
| Lemma 2.2 & Table 1 | Sec. 2 (ll. 187–267) | `totientRatio_lt_two_thirds_of_even_gt_two`, `exists_isNTLPair_three_iff_ne_sixteen_of_even_gt_two`, `exists_isNTLPair_three_of_card_{sixtyFour,twoHundredFiftySix}` | [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean), [`SmallFields.lean`](Papers/arxiv_2608_27318/SmallFields.lean) |
| Lemma 2.3 & Table 2 | Sec. 2 (ll. 268–362) | `totientRatio_lt_six_sevenths_of_odd_mul_three`, `exists_isNTLPair_seven_of_odd_mul_three`, `exists_isNTLPair_seven_of_card_fiveHundredTwelve` | [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean), [`SmallFields.lean`](Papers/arxiv_2608_27318/SmallFields.lean) |
| Table 3 (`p ≤ 100`) | Sec. 2 (ll. 363–392) | `orderOf_two_zmod_table`, `twenty_three_le_of_least_prime_dvd_two_pow_sub_one` | [`OrderTwo.lean`](Papers/arxiv_2608_27318/OrderTwo.lean) |
| Theorem 2.4 | Sec. 2 (ll. 393–417) | `prod_totient_ge_of_card_primeFactors_le_four`, `nine_mul_pow_four_lt_two_pow_of_totientRatio_lt`, `exists_isNTLPair_of_odd_not_three_dvd_of_totientRatio_lt` | [`OrderTwo.lean`](Papers/arxiv_2608_27318/OrderTwo.lean), [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean) |
| Section 2 Remark (`q = 2, 4, 8`) | Sec. 2 (ll. 419–421) | `excluded_small_two_pows_summary`, `no_isNTLPair_three_of_card_four`, `no_isNTLPair_seven_of_card_eight` | [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean), [`SmallFields.lean`](Papers/arxiv_2608_27318/SmallFields.lean) |
| Section 3 Lemma (`𝔽_{16}` has `2` NP pairs) | Sec. 3 (ll. 424–461) | `card_npPairFinset_of_card_sixteen`, `exists_isNPPair_of_card_sixteen`, `no_isNTLPair_three_of_card_sixteen` | [`SmallFields.lean`](Papers/arxiv_2608_27318/SmallFields.lean) |

## Non-Vacuity Witnesses

To verify that all hypothesis bundles are jointly inhabited on genuine finite fields across every branch of the proof, [`MainTheorems.lean`](Papers/arxiv_2608_27318/MainTheorems.lean) establishes four concrete witnesses on `GaloisField 2 k`:

- `FiniteField.galoisField_two_six_witness` (`q = 64`, even exponent `k = 6`, `ℓ = 3`)
- `FiniteField.galoisField_two_nine_witness` (`q = 512`, odd multiple of `3`, `k = 9`, `ℓ = 7`)
- `FiniteField.galoisField_two_pow_8855_witness` (`q = 2^8855`, `k = 8855 = 5 · 7 · 11 · 23`, `ℓ = 23`, kept symbolic without expanding `2^8855`)
- `FiniteField.galoisField_two_four_witness` (`q = 16`, threshold case where `NT3` pairs do not exist while exactly `2` NP pairs exist)
