# Unconditional Primality Certificates for the Hexagonal $3$-Smooth Family $p = 3m(m+1) + 1$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hassane Bakkaoui, *"Unconditional Primality Certificates for the Hexagonal $3$-smooth Family $p = 3m(m+1) + 1$: Deterministic Pocklington Witnesses and Arithmetic Filters"* (`arXiv:2606.18859v1`).

## Formalization Notes

1. **Table 4 (Section 6, lines 481–482 of `paper_IV.tex`, `arXiv:2606.18859v1`)**:
   - Row 2 reports $(a, b) = (6213, 6740)$ as an unconditional prime certificate with $10\,000$ decimal digits, and Row 1 reports $(a, b) = (6212, 6738)$ as having $9\,998$ decimal digits.
   - Because $6213 \equiv 0 \pmod{3}$ and $6740 \equiv 2 \pmod{6}$, the pair $(6213, 6740)$ lies in the forbidden class $(0, 2) \in \mathcal{F}_7$ of Theorem 3.4, so $7 \mid p(6213, 6740)$ and $p(6213, 6740)$ is composite (proved in `Papers.arxiv_2606_18859.cert_pair_6213_6740_composite`).
   - Evaluating the logarithmic digit-count formula $D(a, b) = \lfloor 2a\log_{10} 2 + (2b + 1)\log_{10} 3 \rfloor + 1$ of Definition 2.1 gives $D(6212, 6738) = 10\,171$ and $D(6213, 6740) = 10\,173$, whereas Rows 3 and 4 match $D(12228, 13242) = 19\,999$ and $D(19435, 19173) = 29\,998$ (`Papers.arxiv_2606_18859.cert_pairs_digit_counts`).

## Source & Attribution

- **Title**: *Unconditional Primality Certificates for the Hexagonal $3$-smooth Family $p = 3m(m+1) + 1$: Deterministic Pocklington Witnesses and Arithmetic Filters*
- **Author(s)**: Hassane Bakkaoui
- **Copyright**: Copyright © 2026 Hassane Bakkaoui (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.18859 (`arXiv:2606.18859v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: All definitions, lemmas, propositions, theorems, and corollaries in Sections 2–4 and the Appendix of `arXiv:2606.18859v1` are formalized in full, including:
  - Explicit factorization $p(a, b) - 1 = F(a, b) m(a, b)$ with $F(a, b) = 2^a 3^{b+1} > \sqrt{p(a, b)}$ (Lemma 2.2) and the two-witness Pocklington–Lehmer criterion (Theorem 2.3, Corollary 2.4).
  - All three arithmetic filters (Theorems 3.1, 3.2, 3.4, Corollary 3.3, and Table 1).
  - Deterministic witness characterizations $w_2 = 5 \iff a - b \equiv 1, 2 \pmod{4}$ (Theorem 4.1) and $w_3 = 7 \iff m \not\equiv 2 \pmod{7}$ (Theorem 4.5), the Eisenstein integer factorization $p = \pi \overline{\pi}$ in $\mathbb{Z}[\omega]$ (Lemma 4.3), the cubic character of $7$ for $m \equiv 2 \pmod{3}$ (Proposition 4.4) and for the general centred hexagonal family modulo $21$ (Proposition 4.7), and the deterministic witness-selection rule (Corollary 4.9).
  - Exact congruence and logarithmic decimal digit-count checks for the four certificate parameter pairs of Table 4 (`cert_pairs_witness_congruences`, `cert_pairs_digit_counts`), plus the conditional certification theorem `subfamilyP_prime_of_five_seven_modexp` and kernel-checked primality proofs for small subfamily primes ($p(2, 1) = 397$, $p(1, 2) = 919$, $p(2, 3) = 34669$). Empirical search timings, heuristic filter percentages dependent on the trial-division bound $L$, and large-integer ($29\,998$-digit) modular exponentiation benchmarks are outside the symbolic theorem scope.

## Module Map

- [`Papers/arxiv-2606.18859.lean`](Papers/arxiv_2606_18859/): root export module.
- [`Papers/arxiv-2606.18859/Defs.lean`](Papers/arxiv_2606_18859/Defs.lean): `hexagonalNumber`, `subfamilyM`, `subfamilyP`, `subfamilyF`, `digitCountEstimate`, `IsPocklingtonWitness`, `forbiddenMod7Set`, `invalidW3Mod7Set`, and `cubicResidueClassesMod21`.
- [`Papers/arxiv-2606.18859/PocklingtonFilters.lean`](Papers/arxiv_2606_18859/PocklingtonFilters.lean): Lemma 2.2, Theorem 2.3, Corollary 2.4, Theorem 3.1, Theorem 3.2, Corollary 3.3, Theorem 3.4, and Table 1.
- [`Papers/arxiv-2606.18859/WitnessTwo.lean`](Papers/arxiv_2606_18859/WitnessTwo.lean): Theorem 4.1, Remark 4.2, and deterministic quadratic witness selector `selectW2`.
- [`Papers/arxiv-2606.18859/CubicCharacter.lean`](Papers/arxiv_2606_18859/CubicCharacter.lean): Lemma 4.3, Proposition 4.4, Theorem 4.5, Proposition 4.7, Table 2, and Table 3.
- [`Papers/arxiv-2606.18859/Certificates.lean`](Papers/arxiv_2606_18859/Certificates.lean): Corollary 4.9 (`selectW3`, non-universality of $(5, 7)$, cubic non-residue density), Table 4 congruence/digit-count verifications, and small subfamily prime certificates.
- `## Formalization Notes`: formalization notes on `arXiv:2606.18859v1`.
