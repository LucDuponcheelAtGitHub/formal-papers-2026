# Unimodular Zeros of Selmer's Harmonic Trinomials (`arXiv:2610.22132`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of:

- **Title:** *Unimodular Zeros of Selmer's Harmonic Trinomials*
- **Authors:** Gerardo Barrera, Waldemar Barrera, and Juan Pablo Navarrete
- **Source:** `arXiv:2610.22132` (2026-10-15), compiled manuscript
  `Unimodular_harmonic_trinomials.tex`

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *Unimodular Zeros of Selmer's Harmonic Trinomials*
- **Author(s)**: Gerardo Barrera, Waldemar Barrera, Juan Pablo Navarrete
- **Copyright**: Copyright © 2026 Gerardo Barrera, Waldemar Barrera, Juan Pablo Navarrete (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.22132 (`arXiv:2610.22132v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, equations, lemmas, remarks, classification theorems, and
explicit root formulas in the manuscript are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no `sorry`s or external axioms.

In the `(-1, -1)` case, expressing the congruence as `(4 * (n₀ : ℤ) - (k₀ : ℤ)) ≡ 0 [ZMOD 6]`
allows `HarmonicTrinomial.unimodular_zeros_classification` and
`HarmonicTrinomial.unimodular_zeros_explicit` to hold for arbitrary $n \in \mathbb{N}$ and $k \ge 1$
with $\varepsilon, \delta \in \{-1, 1\}$, strictly generalizing the manuscript's standing assumption
$n > k \ge 1$. Under the additional hypothesis $k < n$,
`HarmonicTrinomial.unimodularZeros_neg_one_neg_one_nat` recovers the truncated natural-number
congruence $4 n_0 - k_0 \equiv 0 \pmod{6}$.

## Source-to-Module Mapping

| Manuscript item (`Unimodular_harmonic_trinomials.tex`) | Module | Key Lean declarations (`HarmonicTrinomial.*`) |
|:--- |:--- |:--- |
| Harmonic trinomial definition (`eq:H`) | `Defs.lean` | `harmonicTrinomial`, `harmonicTrinomial_starRingEnd`, `unimodularZeros`, `conj_mem_unimodularZeros` |
| Polynomial reduction (`eq:polynomial-reduction`) | `Defs.lean` | `selmerReductionPoly`, `harmonicTrinomial_eq_mul_selmerReductionPoly`, `mem_unimodularZeros_iff_isRoot`, `unimodularZeros_finite` |
| Normalized exponents (`eq:n0k0`), angle $\theta$, congruences | `Defs.lean` | `unimodularTheta`, `unimodularCongruence`, `intModEq_four_sub_zero_iff_natModEq` |
| Explicit root formulas (`eq:explicit-roots`, `eq:roots`) | `Defs.lean`, `Reduction.lean`, `MainTheorem.lean` | `explicitZeroPos`, `explicitZeroNeg`, `anglePreimage`, `explicitZeroPos_injOn`, `explicitZeroNeg_injOn` |
| Unit-circle equation lemma (`lem:geometry`) | `GeometryAndRoots.lean` | `zeta`, `unit_add_add_one_eq_zero_iff`, `unit_add_sub_one_eq_zero_iff`, `unit_sub_add_one_eq_zero_iff`, `unit_sub_sub_one_eq_zero_iff` |
| Orders of cube and sixth roots (`rem:primitive`) | `GeometryAndRoots.lean` | `pow_three_eq_one_iff`, `pow_six_eq_one_iff`, `isPrimitiveRoot_zeta`, `isPrimitiveRoot_six_iff`, `orderOf_eq_six_iff`, `zeta_zpow_eq_zeta_zpow_iff`, `neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff` |
| Reduction lemma (`lem:reduction`, `eq:reduced`) | `Reduction.lean` | `reducedZeros`, `harmonicTrinomial_eq_reduced`, `mem_unimodularZeros_iff_pow_gcd_mem_reducedZeros`, `unitCircle_pow_preimage_ncard`, `reduction_lemma` |
| Main classification theorem (`thm:main`) | `MainTheorem.lean` | `mem_reducedZeros_iff_of_coprime`, `unimodular_zeros_classification`, `unimodularZeros_one_one`, `unimodularZeros_one_neg_one`, `unimodularZeros_neg_one_one`, `unimodularZeros_neg_one_neg_one`, `unimodularZeros_neg_one_neg_one_nat` |
| Explicit characterization (`cor:explicit`) | `MainTheorem.lean` | `unimodular_zeros_explicit`, `mem_unimodularZeros_explicit_iff` |
| Concrete parameter checks (`(8, 2)`, `(21, 3)`, `(10, 4)`, `(4, 2)`) | `MainTheorem.lean` | `witness_one_one`, `witness_one_neg_one`, `witness_neg_one_one`, `witness_neg_one_neg_one`, `witness_empty_one_one` |
