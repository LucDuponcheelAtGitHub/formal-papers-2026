# A Note on Carmichael Numbers of the form $N=(d+1)(3d+1)(4d+1)$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Note on Carmichael Numbers of the form $ N=(d+1)(3d+1)(4d+1)$*
- **Author(s)**: Hayat Bensella
- **Copyright**: Copyright © 2026 Hayat Bensella (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.24042 (`arXiv:2610.24042v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, criteria, theorems, corollaries, and numerical examples of `arXiv:2610.24042v1` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (`Korselt.lean`)**: Definition of Carmichael numbers (`IsCarmichael`), equivalence between natural-number and integer modular congruence formulations (`isCarmichael_iff_intModEq`), structural properties via Carmichael's reduced totient function $\lambda(N)$ (oddness, squarefreeness, and $p - 1 \mid N - 1$ for primes $p \mid N$), Korselt's criterion (`korselt_criterion` and `isCarmichael_iff_korselt`), specialization to three pairwise distinct primes (`isCarmichael_mul_three_primes`), and Chernick's construction $(6k + 1)(12k + 1)(18k + 1)$ (`chernick_isCarmichael`).
- **Section 2 (`CubicFamily.lean`)**:
  - Polynomial expansion $N(d) = (d + 1)(3d + 1)(4d + 1) = 12d^3 + 19d^2 + 8d + 1$ and $N(d) - 1 = d(12d^2 + 19d + 8)$, modular equivalences $3d \mid N(d) - 1 \iff d \equiv 1 \pmod 3$ and $4d \mid N(d) - 1 \iff d \equiv 0 \pmod 4$, Chinese remainder combination $d \equiv 4 \pmod{12}$, and the main characterization theorem (`thm_main`, plus `thm_main_of_prime` deriving positivity and parity of $d$ from primality of $d + 1$ and $3d + 1$).
  - Subsection 2.1 (`tab:examples`): Verification of all three numerical examples $d = 4$ ($N = 1105$), $d = 112$ ($N = 17098369$), and $d = 400$ ($N = 771043201$) (`example_d_eq_4`, `example_d_eq_112`, `example_d_eq_400`, `table_examples_all`).
  - Subsection 2.2 (`cor:power-two`): Complete classification of the power-of-two specialization $d = 2^m$ ($m \ge 1$), proving via modulo $12$ and modulo $5$ divisibility arguments that $N = (2^m + 1)(3 \cdot 2^m + 1)(2^{m+2} + 1)$ with all three factors prime is a Carmichael number if and only if $m = 2$, yielding $N = 1105$ (`cor_power_two`, `cor_power_two_iff`).
- **Section 3 (`Further questions`)**: Remarks on the open problem of whether infinitely many $d \equiv 4 \pmod{12}$ make $d + 1$, $3d + 1$, and $4d + 1$ simultaneously prime (no formal claim asserted in the source).

## Section-to-Module Mapping

| Paper Section | File | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: Carmichael numbers, Korselt's criterion, Chernick's family) | `Papers/arxiv-2610.24042/Korselt.lean` | `IsCarmichael`, `isCarmichael_def`, `isCarmichael_iff_intModEq`, `IsCarmichael.carmichael_dvd`, `IsCarmichael.odd`, `IsCarmichael.squarefree`, `IsCarmichael.sub_one_dvd_sub_one`, `korselt_criterion`, `isCarmichael_iff_korselt`, `isCarmichael_mul_three_primes`, `chernick_isCarmichael` |
| Section 2 (Main theorem and proof, `thm:main`) | `Papers/arxiv-2610.24042/CubicFamily.lean` | `familyN`, `familyN_def`, `familyN_eq_poly`, `familyN_sub_one`, `first_factor_sub_one_dvd_familyN_sub_one`, `three_dvd_quadratic_iff`, `second_factor_sub_one_dvd_iff`, `four_dvd_quadratic_iff`, `third_factor_sub_one_dvd_iff`, `mod_twelve_iff_mod_three_and_mod_four`, `pos_and_even_of_prime_factors`, `thm_main_of_prime`, `thm_main` |
| Section 2.1 (Examples, `tab:examples`) | `Papers/arxiv-2610.24042/CubicFamily.lean` | `example_d_eq_4`, `example_d_eq_112`, `example_d_eq_400`, `table_examples_all` |
| Section 2.2 (The special case $d = 2^m$, `cor:power-two`) | `Papers/arxiv-2610.24042/CubicFamily.lean` | `two_pow_familyN_eq`, `two_pow_modEq_four_mod_twelve_iff`, `five_dvd_two_pow_add_one_of_mod_four_eq_two`, `five_dvd_two_pow_add_two_add_one_of_mod_four_eq_zero`, `cor_power_two_iff`, `cor_power_two` |
