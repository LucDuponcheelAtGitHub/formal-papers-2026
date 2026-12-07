# On the 3-adic Valuation of a Cubic Binomial Sum

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Valentio Iverson**, *On the 3-adic Valuation of a Cubic Binomial Sum* (`arXiv:2603.11069`), proving the conjecture of Alekseyev, Amdeberhan, Shallit, and Vukusic on the exact 3-adic valuation of $\sum_{r = 0}^n \binom{n}{r}^3 2^r$.

## Source & Attribution

- **Title**: *On the 3-adic Valuation of a Cubic Binomial Sum*
- **Author(s)**: Valentio Iverson (Department of Pure Mathematics, University of Waterloo)
- **Copyright**: Copyright © 2026 Valentio Iverson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.11069 (`arXiv:2603.11069v1`, posted 2026-03-10); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2603_11069.lean` and `Papers/arxiv_2603_11069/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, identity, lemma, and theorem in `arXiv:2603.11069` is formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproven conjecture hypotheses:

- **MacMahon's cubic binomial identity (Theorem 2)**: proved combinatorially at the natural-number level via the Foata–Strehl squared-binomial identity and Vandermonde convolution, then lifted over any commutative semiring `R` (`macMahon_identity`, `macMahon_identity_of_pos`, `macMahon_identity_nat`), together with the specialization at $x = 2$, $y = 1$ rewriting $S_n = \sum_{r = 0}^n \binom{n}{r}^3 2^r$ as $\sum_{r = 0}^{\lfloor n / 2 \rfloor} A_r$ where $A_r = \binom{n + r}{3r}\binom{2r}{r}\binom{3r}{r} 2^r 3^{n - 2r}$.
- **Legendre valuation identity and parity dominance (Section 2)**: base-3 Legendre formula yielding $\nu_3\!\left(\binom{2k}{k}\binom{3k}{k}\right) = s_3(k)$ (`(Nat.digits 3 k).sum`), strict lower bounds $\nu_3(A_r) \ge s_3(m) + 1$ (for $n = 2m$, $r < m$) and $\nu_3(A_r) \ge s_3(m) + 2$ (for $n = 2m + 1$, $r < m$) via subadditivity of the ternary digit sum, and an elementary ultrametric unique-minimum valuation lemma for finite sums in `ℕ`.
- **Main theorem (Theorem 1)**: for every integer $n \ge 1$ (and extending to $n = 0$),
  $$\nu_3\!\left(\sum_{r = 0}^n \binom{n}{r}^3 2^r\right) = \begin{cases} s_3\!\left(\dfrac{n - 1}{2}\right) + 1 & \text{if } n \text{ is odd}, \\[1ex] s_3\!\left(\dfrac{n}{2}\right) & \text{if } n \text{ is even}, \end{cases}$$
  formalized for `padicValNat 3`, `multiplicity 3`, and `padicValInt 3`, along with explicit odd/even specializations and concrete benchmark evaluations through $n = 6$ (including the carry-reset drop $\nu_3(S_6) = 1 < 3 = \nu_3(S_5)$).

## Section-to-Module Mapping

| Paper Section (`arXiv:2603.11069`) | Lean Module | Key Declarations (in `Papers.arxiv_2603_11069`) |
|:--- |:--- |:--- |
| Umbrella export | `Papers/arxiv_2603_11069.lean` | Re-exports `MacMahon` and `CubicValuation` |
| §2 Definition of $S_n$, Theorem 2 (MacMahon's Identity), and transformed summands $A_r$ (lines 80–97) | `Papers/arxiv_2603_11069/MacMahon.lean` | `add_choose_sq`, `choose_pow_three`, `macMahon_identity`, `macMahon_identity_of_pos`, `macMahon_identity_nat`, `sum_range_choose_pow_three`, `cubicBinomialSum`, `macMahonSummand`, `cubicBinomialSum_eq_sum_choose_two_mul`, `cubicBinomialSum_eq_sum_macMahonSummand` |
| §1 Theorem 1 & §2 Legendre valuation identity (`eq:valuation`) and parity analysis (lines 67–77, 98–149) | `Papers/arxiv_2603_11069/CubicValuation.lean` | `two_mul_padicValNat_three_factorial`, `padicValNat_three_choose_two_mul_mul_choose_three_mul`, `padicValNat_sum_range_succ_eq_last_of_lt`, `padicValNat_three_cubicBinomialSum_two_mul`, `padicValNat_three_cubicBinomialSum_two_mul_add_one`, `padicValNat_three_cubicBinomialSum`, `padicValNat_three_sum_choose_pow_three_mul_two_pow`, `multiplicity_three_sum_choose_pow_three_mul_two_pow`, `padicValInt_three_sum_choose_pow_three_mul_two_pow` |

See `## Formalization Notes` for formalization notes status (`None.`).
