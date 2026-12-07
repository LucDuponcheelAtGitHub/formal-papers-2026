# Admissible sets of integers in imaginary quadratic fields of class number 1

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Daniel Shiu's preprint *"Admissible sets of integers in imaginary quadratic fields of class number 1"* (`arXiv:2610.34556v2`, submitted 2026-10-25, revised 2026-11-02; compiled TeX `admissible_gauss.tex`, lines 1–719).

## Formalization Notes

All references below refer to the compiled LaTeX source `admissible_gauss.tex` (lines 1–719) of Daniel Shiu, *"Admissible sets of integers in imaginary quadratic fields of class number 1"*, `arXiv:2610.34556v2` (revised 2026-11-02).

### 1. Omitted sieving primes in Figure 1 and Appendix A (`admissible_gauss.tex`, lines 154, 158, 447, 596)

- **Source location**: Section 2, Figure 1 (lines 146–165; rows on lines 154 and 158), and Appendix A (lines 447 and 596).
- **Note**:
  - For $\Delta = -7$, Figure 1 and Appendix A list the split/ramified primes below $50$ as $\{2, 7, 11, 23, 29, 43\}$ (written as $2\cdot 7\cdot 11\cdot 23\cdot 23\cdot 29\cdot 43$ in line 447), omitting the split prime $37$ (for example, $\mathcal{N}(-1 + 4\alpha_7) = (-1)^2 - (-1)\cdot 4 + 2\cdot 4^2 = 37$).
  - For $\Delta = -43$, Figure 1 and Appendix A list $\{11, 13, 17, 23, 31, 41, 47\}$, omitting the ramified prime $43$ (for example, $\mathcal{N}(1 + 2\alpha_{43}) = 1^2 - 1\cdot 2 + 11\cdot 2^2 = 43$).
- **Lean witness and resolution**:
  - `exists_prime_ideal_absNorm_37_heegnerField_seven` and `exists_prime_ideal_absNorm_43_heegnerField_fortythree` (`LineSegments.lean`) exhibit nonzero prime ideals of absolute norms $37$ and $43$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{-7})}$ and $\mathcal{O}_{\mathbb{Q}(\sqrt{-43})}$, respectively.
  - `not_isIdealAdmissible_primorial_seven_without_37` and `not_isIdealAdmissible_primorial_fortythree_without_43` construct explicit $50$-element rational-integer sets avoiding one residue class modulo every prime listed in those rows of Figure 1 that nevertheless fail `IsIdealAdmissible` at $37$ and $43$.
  - Sieving with the complete prime lists (`nonInertPrimesLeFifty 7` including $37$ and `nonInertPrimesLeFifty 43` including $43$) preserves every diameter entry in Figure 1 and Theorem 1 (`table1Set`, `isIdealAdmissible_table1Set`, `theorem_one`).

### 2. Appendix A rational intervals (`admissible_gauss.tex`, lines 141, 412, 447, 556, 596, 678)

- **Source location**: Section 2 line 141 and Appendix A lines 412, 447, 556, 596, and 678.
- **Note**:
  - For $\Delta = -4$, $[68917, 69053]$ contains $137$ integers of which $45$ (closed interval) or $44$ (half-open interval $[68917, 69053)$) are coprime to $2\cdot 5\cdot 13\cdot 17\cdot 29\cdot 37\cdot 41$, rather than $50$.
  - For $\Delta = -7$, the half-open interval $[43595, 43722)$ (and closed interval $[43595, 43722]$) contains $50$ integers coprime to $2\cdot 7\cdot 11\cdot 23\cdot 29\cdot 43$, and $48$ once the split prime $37$ is included.
  - For $\Delta = -19$, line 556 prints $[663071, 663052]$ with reversed endpoints ($663052 < 663071$), and the $81$-integer interval $[663071, 663151]$ contains $48$ coprime integers rather than $50$.
  - For $\Delta = -43$, $[11306531, 11306591)$ has $60$ integers with $50$ coprime to $11\cdot 13\cdot 17\cdot 23\cdot 31\cdot 41\cdot 47$ and $49$ once $43$ is included, whereas the closed interval $[11306531, 11306591]$ has $61$ integers ($50$ coprime when including $43$).
  - For $\Delta = -163$, $[830591, 830642)$ has $51$ integers with $49$ coprime to $41\cdot 43\cdot 47$, whereas the closed interval $[830591, 830642]$ ($52$ integers) has $50$ coprime elements.
- **Lean witness and resolution**:
  - `appendix_interval_four_coprime_count`, `appendix_interval_seven_coprime_count`, `appendix_interval_nineteen_coprime_count`, `appendix_interval_fortythree_coprime_count`, and `appendix_other_intervals_coprime_count` (`LineSegments.lean`) verify the exact counts above, while `table1Set Δ 50` provides verified $50$-element ideal-admissible sets of diameter at most $D$ for all nine fields (`isIdealAdmissible_table1Set`, `theorem_one`).

### 3. Strict versus non-strict inequalities in Theorem 2 (`admissible_gauss.tex`, lines 96–99, 231, 284)

- **Source location**: Section 1, Theorem 2 (lines 93–100), Section 3, Figure 4 (lines 222–241; row on line 231) and line 284, and Appendix A.
- **Note**:
  - Theorem 2 asserts infinitely many prime pairs $\pi_1, \pi_2$ with $\mathcal{N}(\pi_1 - \pi_2) < B$ for $B = 147, 452, 454, 441, 397, 341, 400, 503$ ($\Delta = 3, 7, 8, 11, 19, 43, 67, 163$), citing the bolded Figure 4 / Appendix A sets in line 284.
  - Because an admissible $50$-tuple $H$ establishes infinitely many prime pairs with $\mathcal{N}(\pi_1 - \pi_2) \le \mathrm{diam}(H)$, sets whose exact norm diameter equals $B$ establish $\le B$ rather than strict $< B$. All eight Appendix A sets for $\Delta \in \{3, 7, 8, 11, 19, 43, 67, 163\}$ satisfy $\mathrm{diam}(H) = B$. (For $\Delta = -67$, Appendix A lists $51$ elements rather than $50$.)
- **Lean witness and resolution**:
  - `normDiam_appendixDiscSet`, `exists_maxPair_appendixDiscSet`, and `not_normDiam_appendixDiscSet_lt` (`DiscSets.lean`) establish exact equality $\mathrm{diam}(H) = B$ and exhibit diameter-attaining pairs for all eight discriminants $\Delta \in \{3, 7, 8, 11, 19, 43, 67, 163\}$ (e.g., `maxPair_appendixDiscSet_three` shows $(6 + 5\omega, -7 - 6\omega)$ has norm difference $147$).
  - For $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$, `strictDiscSet Δ` provides explicit $50$-element ideal-admissible sets of norm diameters $448, 450, 432, 387, 337, 389, 499 < B$ (in particular, removing $10$ from the $51$-element set `appendixDiscSet 67` reduces the diameter from $400$ to $389$ via `strictDiscSet_sixty_seven_eq_erase`, and Figure 4 line 231 already records diameter $450 < 454$ for $\Delta = -8$), proving the strict inequalities in `theorem_two_strict`.
  - For $\Delta = 3$, `theorem_two_eisenstein_le` formalizes the non-strict bound $|\mathcal{N}(\pi_1 - \pi_2)| \le 147$ justified by `appendixDiscSet 3`.

### 4. Section 4 generator sign for $\Delta = 7$ (`admissible_gauss.tex`, lines 291–301)

- **Source location**: Section 4, lines 291–297 vs. line 301.
- **Note**:
  - Lines 291–297 define $\alpha_\Delta = (1 + \sqrt{-\Delta})/2$ for $\Delta \in \{163, 67, 43, 19, 11\}$, and line 301 writes the shifted seven-element set $\{3 + 2\alpha_7, 3 + 4\alpha_7, 5 + 2\alpha_7, 5 + 4\alpha_7, 5 + 6\alpha_7, 7 + 4\alpha_7, 7 + 6\alpha_7\}$ without redefining $\alpha_7$.
  - Under $\beta_7 = (1 + \sqrt{-7})/2$, the norm form is $a^2 + ab + 2b^2$, so $\mathcal{N}(5 + 4\beta_7) = 77$ is composite and $\mathcal{N}((3 + 2\beta_7) - (5 + 4\beta_7)) = 16 > 8$. Under $\alpha_7 = (-1 + \sqrt{-7})/2$ (consistent with $a^2 - ab + 2b^2$ in Theorem 1 line 88 and Appendix A), all seven elements are prime and lie inside the closed disc of radius $8$ around $5 + 4\alpha_7$.
- **Lean witness and resolution**:
  - `delta_seven_plus_sign_erratum` (`HardyLittlewoodCounterexamples.lean`) verifies both $\mathcal{N}(5 + 4\beta_7) = 77$ (non-prime) and $\mathcal{N}((3 + 2\beta_7) - (5 + 4\beta_7)) = 16 \notin \{0, \dots, 8\}$, while `discPrimeCount_seven_witness` and `not_extendedSecondHardyLittlewood_seven` use `shiuOrder 7` ($\alpha_7 = (-1 + \sqrt{-7})/2$) to verify $\pi(5 + 4\alpha_7, 8) = 7 > 6 = \pi(0, 8)$.

### 5. Section 5 origin lattice count and Figure 8 entry for $\Delta = -4$ (`admissible_gauss.tex`, lines 313, 352)

- **Source location**: Section 5, Equation (6) (line 313) and Figure 8 (lines 344–364; entry on line 352).
- **Note**:
  - In line 313, the strict origin norm disc $\{\eta \in \mathcal{O}_K : \mathcal{N}(\eta) < A\}$ ($A > 0$) also contains $0$, so its exact cardinality is $1 + w \sum_{I \neq 0 : \mathcal{N}(I) < A} 1$ rather than $w \sum_{I : \mathcal{N}(I) < A} 1$ (and if $I = 0$ were included in the sum, $0$ would be counted with multiplicity $w$ rather than $1$).
  - In line 352, the row $\Delta = -4$ of Figure 8 lists $A_{\mathbb{Q}(i)}(4)/\log 4 = -0.5$. Because $2$ ramifies in $\mathbb{Z}[i]$ into the single prime ideal $\langle 1 + i\rangle$ of norm $2$ and $3$ is inert (ideal norm $9 > 4$), $A_{\mathbb{Q}(i)}(4) = (\log 2)/2 - \log 4$, giving $A_{\mathbb{Q}(i)}(4)/\log 4 = 1/4 - 1 = -3/4 = -0.75$ rather than $-0.5$. (Consequently the values $A_{\mathbb{Q}(i)}(x)/\log x$ for $x = 16, 64, 256$ also shift.)
- **Lean witness**: `card_strictNormDisc_zero_eq` proves `Nat.card {η : 𝓞 K // (Algebra.norm ℤ η).natAbs < A} = 1 + Nat.card (𝓞 K)ˣ * Nat.card {I ≠ ⊥ // Ideal.absNorm I < A}` for `0 < A`, `card_strictNormDisc_zero_heegner_four_ne` disproves both `w * #{I ≠ ⊥ : N(I) < A}` and `w * #{I : N(I) < A}` in `heegnerField 4` for `0 < A`, and `shiuAdvantageA_heegnerField_four_at_four` proves `shiuAdvantageA (heegnerField 4) 4 / Real.log 4 = -3 / 4` and `≠ -1 / 2` (`SectionFiveIdentities.lean`).

## Conditional Hypotheses

All declarations in this repository are proved under **standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry` and zero custom `axiom` declarations. Three explicit `: Prop` hypotheses are carried in the prime-gap and Hensley–Richards theorems and are separated by mathematical status below:

1. **Unproved extension of $k(2) \le 50$ to class-number-one imaginary quadratic fields $\Delta \neq 4$ (`VatwaniLineSieveProperty (heegnerField Δ)` and `VatwaniDiscSieveProperty (heegnerField Δ)` for $\Delta \in \{3, 7, 8, 11, 19, 43, 67, 163\}$)**:
   - Section 1 (`admissible_gauss.tex`, line 78) asserts without proof that the Gaussian-prime $k(2) \le 50$ sieve theorem of Vatwani (2017) extends to the other eight imaginary quadratic fields of class number $1$ (the general number-field theorem of Castillo–Hall–Lemke Oliver–Pollack–Thompson 2015 does not establish the explicit bound $k(2) \le 50$ for these fields).
   - Affected declarations: `theorem_one_disc_neg_eight`, `theorem_one_odd`, the $\Delta \neq 4$ branches of `theorem_one`, `vatwani_int_shift_bound`, and `infinite_prime_pairs_mul_int_shift_*` (`LineSegments.lean`), plus `theorem_two_strict`, `theorem_two_eisenstein_le`, and `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible` (`DiscSets.lean`).
2. **Published Gaussian-prime sieve theorem ($\Delta = 4$, Vatwani 2017, *J. Number Theory* 171, Theorems 1.4, 12.3, and 13.1)**:
   - For $\Delta = 4$ ($\mathbb{Q}(i)$), the $k(2) \le 50$ sieve theorem is a published peer-reviewed result. In the current Lean development, the $\Delta = 4$ declarations (`theorem_one_gaussian`, `theorem_two_gaussian`, `theorem_two_gaussianInt`, and the $\Delta = 4$ instances of `theorem_one`, `vatwani_int_shift_bound`, `infinite_prime_pairs_mul_int_shift_*`, and `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible`) carry `VatwaniLineSieveProperty (heegnerField 4)` / `VatwaniDiscSieveProperty (heegnerField 4)` as explicit `: Prop` parameters.
3. **Open first Hardy–Littlewood conjecture (`NumberField.RingOfIntegers.FirstHardyLittlewoodConjecture K`)**:
   - Used solely in the Section 4 Hensley–Richards incompatibility proposition `not_extendedSecondHardyLittlewood_of_isIdealAdmissible_of_firstHL` (`HardyLittlewoodCounterexamples.lean`). Theorem 3 (`theorem_three`) itself is completely unconditional.

## Source & Attribution

- **Title**: *Admissible sets of integers in imaginary quadratic fields of class number 1*
- **Author(s)**: Daniel Shiu
- **Copyright**: Copyright © 2026 Daniel Shiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34556v2 (`arXiv:2610.34556v2`); arXiv math.NT / cs.DM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All admissible-set constructions, ideal-admissibility proofs, norm-diameter evaluations, Theorem 3, and Section 4–5 identities are proved **unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry` and zero custom `axiom` declarations, while the bounded prime-gap corollaries in Theorems 1 and 2 and Equation (1) take the sieve hypotheses documented in `## Conditional Hypotheses`:

- **Unconditionally proved under standard Lean axioms**:
  - Canonical fields `heegnerField Δ` ($\mathbb{Q}(\sqrt{-\Delta})$) for the nine Heegner discriminants $\Delta \in \{3, 4, 7, 8, 11, 19, 43, 67, 163\}$ with degree, field discriminant $-\Delta$, class number $1$, and PID/UFD instances (`QuadraticModels.lean`).
  - Explicit integral coordinate isomorphisms to `GaussianInt` ($\mathbb{Z}[i]$), `orderEight` ($\mathbb{Z}[\sqrt{-2}]$), and `shiuOrder Δ` ($\mathbb{Z}[(-1 + \sqrt{-\Delta})/2]$), together with norm/trace formulas, decidable element-primality criteria, norm-disc counting `discPrimeCount` ($\pi(\xi, A)$), unit-group cardinalities ($w = 6, 4, 2$), and the $w$-to-$1$ origin prime-ideal multiplicity identity (`QuadraticModels.lean`).
  - Engelsma's 50-element admissible rational set (`engelsmaSet`, diameter `246`), classification of all non-inert rational primes $p \le 50$ across all nine Heegner fields (`nonInertPrimesLeFifty`), all 27 rational-integer admissible sets for Figure 1 ($k \in \{50, 49, 48\}$) (`table1Set`), explicit non-inert prime witnesses (`37` for $\Delta = 7$, `43` for $\Delta = 43$), and exact Appendix A rational-interval coprime counts (`LineSegments.lean`).
  - Parallelogram identity and the open-disc diameter bound `< 4B`, all nine two-dimensional Appendix A sets (`appendixDiscSet`) with verified ideal-admissibility and exact norm diameters ($147, 218, 452, 454, 441, 397, 341, 400, 503$), and seven 50-element strict-`< B` sets (`strictDiscSet`) with norm diameters $448, 450, 432, 387, 337, 389, 499$ for $\Delta \in \{7, 8, 11, 19, 43, 67, 163\}$ (`DiscSets.lean`).
  - Unconditional refutation of `ExtendedSecondHardyLittlewood` for all eight fields $\Delta \in \{3, 4, 7, 8, 19, 43, 67, 163\}$ (`theorem_three`), Hensley–Richards incompatibility with `FirstHardyLittlewoodConjecture`, the $\Delta = 7$ generator-sign verification (`delta_seven_plus_sign_erratum`), and exhaustive small-disc upper bounds for $\Delta = 11$ at $A_0 \in \{3, 4, 5\}$ (`delta_eleven_no_dense_admissible`) (`HardyLittlewoodCounterexamples.lean`).
  - Exact origin disc counts (`card_strictNormDisc_zero_eq`, `card_strictNormDisc_zero_heegner_four_ne`), Vandermonde hypergeometric normalization, Mertens subsidiary functions `shiuAdvantageA` / `shiuErrorF` (with global series expansion `shiuErrorF_eq_neg_tsum`), and the exact identity `shiuAdvantageA (heegnerField 4) 4 / Real.log 4 = -3 / 4` (`SectionFiveIdentities.lean`).

- **Conditional on the sieve hypotheses in `## Conditional Hypotheses`**:
  - Equation (1) (`vatwani_int_shift_bound`), Theorem 1 (`theorem_one_gaussian`, `theorem_one_disc_neg_eight`, `theorem_one_odd`, `theorem_one`), and the fixed-element scaling theorem (`infinite_prime_pairs_mul_int_shift_of_isIdealAdmissible`, `infinite_prime_pairs_mul_int_shift_table1`) in `LineSegments.lean`.
  - Theorem 2 (`theorem_two_gaussian`, `theorem_two_gaussianInt`, `theorem_two_strict`, `theorem_two_eisenstein_le`) and `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible` in `DiscSets.lean`.
  - Note on $\Delta = 3$ in Theorem 2: the Appendix A Eisenstein set has exact norm diameter $147$, so `theorem_two_eisenstein_le` proves $|\mathcal{N}(\pi_1 - \pi_2)| \le 147$ rather than strict $< 147$; see `## Formalization Notes`.

- **Non-theorem expository prose**: The paper's qualitative Section 3 descriptions of experimental Gaussian sieving algorithms (Zhang, Schinzel, Polymath, odd greedy, pure greedy), speculative Section 1–2 remarks on transferring $k(2) \le 49, 48$ sieve improvements, and informal Section 5 Poisson and asymptotic prime-ideal-theorem heuristics are heuristic discussion rather than formal theorem statements; all definitions, Theorems 1–3 (with the verified $\Delta = 3$ bound $|\mathcal{N}(\pi_1 - \pi_2)| \le 147$ documented in `## Formalization Notes`), all 27 Figure 1 admissible sets ($k \in \{50, 49, 48\}$), all nine Figure 4 / Appendix A disc sets, Section 4 counterexamples and $\Delta = 11$ small-disc bounds, and exact Section 5 identities are formalized in the modules below.

## Section-to-Module Mapping

| Paper section (`admissible_gauss.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| §1 Introduction, Equations (1)–(3), Theorems 1–3 | `QuadraticModels.lean`, `LineSegments.lean`, `DiscSets.lean`, `HardyLittlewoodCounterexamples.lean` | `heegnerField`, `discPrimeCount`, `vatwani_int_shift_bound`, `theorem_one`, `theorem_two_gaussian`, `theorem_two_strict`, `theorem_two_eisenstein_le`, `ExtendedSecondHardyLittlewood`, `theorem_three` |
| §2 Short line segments, Figure 1 (`k = 50, 49, 48`), scaling | `LineSegments.lean` | `engelsmaSet`, `isPrimeAdmissible_engelsmaSet`, `nonInertPrimesLeFifty`, `table1Set`, `isIdealAdmissible_table1Set`, `infinite_prime_pairs_mul_int_shift_table1` |
| §3 Discs containing admissible sets, Figure 4 | `DiscSets.lean` | `norm_int_parallelogram_of_finrank_eq_two`, `normDiam_lt_four_mul_of_forall_natAbs_norm_lt`, `infinite_prime_pairs_norm_sub_lt_four_mul_of_isIdealAdmissible`, `strictDiscSet` |
| §4 Extending the second Hardy–Littlewood conjecture | `HardyLittlewoodCounterexamples.lean` | `admissibleDiscSetThree`/`Four`/`Seven`/`Eight`/`Nineteen`/`LargeOdd`, `not_extendedSecondHardyLittlewood_*`, `delta_seven_plus_sign_erratum`, `delta_eleven_no_dense_admissible` |
| §5 Heuristics, counts, Equations (6)–(7), Figure 8 ($A_K(x) / \log x$) | `QuadraticModels.lean`, `SectionFiveIdentities.lean` | `card_units_heegnerField_*`, `discPrimeCount_zero_heegnerField`, `card_strictNormDisc_zero_eq`, `hypergeometric_pmf_sum_eq_one`, `shiuAdvantageA`, `shiuErrorF`, `shiuErrorF_eq_neg_tsum`, `shiuAdvantageA_heegnerField_four_at_four` |
| Appendix A Explicit admissible sets & intervals | `LineSegments.lean`, `DiscSets.lean` | `appendixDiscSet`, `normDiam_appendixDiscSet`, `strictDiscSet_sixty_seven_eq_erase`, `appendix_interval_*_coprime_count`, `appendix_other_intervals_coprime_count` |

See `## Formalization Notes` for verified statement and computation discrepancies between `arXiv:2610.34556v2` and the formalized results.
