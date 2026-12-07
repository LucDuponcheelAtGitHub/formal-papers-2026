# Asymptotic Areas Between Powers of Sine and Cosine Curves

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2607.24489v1`, proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2607_24489`.

## Formalization Notes

- **Title**: *Asymptotic areas between powers of sine and cosine curves*
- **Author(s)**: Atiratch Laoharenoo, Chanatip Sujsuntinukul
- **Source**: https://arxiv.org/abs/2607.24489 (`arXiv:2607.24489v1`)

None.

## Source & Attribution

- **Title**: *Asymptotic areas between powers of sine and cosine curves*
- **Author(s)**: Atiratch Laoharenoo, Chanatip Sujsuntinukul
- **Copyright**: Copyright © 2026 Atiratch Laoharenoo, Chanatip Sujsuntinukul (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.24489 (`arXiv:2607.24489v1`); arXiv math.CA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, corollaries, theorems, and proofs from `arXiv:2607.24489v1`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no
additional axioms, external pillars, or conditional hypotheses.

Note on natural-number indexing: the source paper uses $\mathbb{N} = \{1, 2, 3, \dots\}$ for
positive integers, whereas Lean's `ℕ` includes `0`. Results whose closed-form expressions divide by
$n - 2m$ for even $n$ (or require $n \equiv 0 \pmod{4}$ with $n \ge 4$) carry the explicit
positivity hypothesis `0 < n`, while parity-odd statements (`Odd n`, which implies `0 < n`) and
identities holding at $n = 0$ as well (`asympSinHalfArea_eq_sub`, `asympCosHalfArea_eq_sub`,
`asympSinArea_one_eq_asympCosArea_one`, and the general-$\rho$ formulas) hold for all `n : ℕ`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2607_24489.lean` | Top-level umbrella re-exporting all modules |
| `Papers/arxiv_2607_24489/Defs.lean` | Integrand differences (`sinPowDiff`, `cosPowDiff`, `sinHarmDiff`, `cosHarmDiff`), finite-frequency integrals (`sinAreaSeq`, `sinHalfAreaSeq`, `cosAreaSeq`, `cosHalfAreaSeq`), asymptotic limits (`asympSinArea`, `asympSinHalfArea`, `asympCosArea`, `asympCosHalfArea`), uniform $2\pi$-Lipschitz regularity, and finite-$k$ reflection/periodicity identities |
| `Papers/arxiv_2607_24489/AsymptoticLimits.lean` | Shifted quotient limits (Lemma 2.1 and Corollary 2.2), finite-cover subsequence convergence (Lemma 2.4), and the Moore-Osgood double-sequence limit theorem (Section 7) |
| `Papers/arxiv_2607_24489/TrigSums.lean` | Finite sine/cosine arithmetic-progression sums and trigonometric power-reduction formulas (Lemma 2.3), harmonic expansions of `sinPowDiff` and `cosPowDiff`, and closed-form sum definitions (`sinAreaFormulaOdd`, `cosAreaFormulaOdd`, `sinAreaFormulaEven`, `cosAreaFormulaEven`) |
| `Papers/arxiv_2607_24489/HarmonicIntegrals.lean` | Asymptotic evaluations of the five alternating harmonic sine and cosine integral sums over zero-free subintervals (Lemmas 2.5, 2.6, and 2.7 / , , ) |
| `Papers/arxiv_2607_24489/ZeroSplitting.lean` | Zero locations, strict sign alternation on subintervals, and absolute-value removal decompositions on $[0, \rho\pi]$ and $[\pi/2, \rho\pi]$ (Sections 3 and 5) |
| `Papers/arxiv_2607_24489/SumRecurrences.lean` | Differentiation and integration-by-parts recurrences for the closed-form trigonometric sums (Section 4), half-interval limit identities (Section 5), and full-period Dombrowski-Dresden sum reductions (Section 5.1) |
| `Papers/arxiv_2607_24489/ExplicitFormulas.lean` | Rational-to-real Moore-Osgood extension on `(0, 1 / 2)` (Section 7), closed-form evaluations of $I_{n,\rho}$ and $J_{n,\rho}$ on `[0, 1 / 2]` (Theorem 1.1), and two-step recurrences on `[0, 1 / 2]` (Theorem 1.2) |
| `Papers/arxiv_2607_24489/MainTheorems.lean` | Half-interval reflection identities on `[1 / 2, 1]` (Theorem 1.3), recurrences on `[1 / 2, 1]` (Corollary 1.4), full-period coincidence $I_{n,1} = J_{n,1}$ and Dombrowski-Dresden formulas on $[0, \pi]$ (Section 5.1 and Section 1), and general-$\rho$ periodicity/reflection reductions for all $\rho \ge 0$ (Theorem 1.5) |

## Main Results Correspondence

- **Theorem 1.1**: `asympSinArea_odd`, `asympCosArea_odd`, `asympSinArea_even`,
  `asympCosArea_even` (with convergence theorems `tendsto_sinAreaSeq_odd`, `tendsto_cosAreaSeq_odd`,
  `tendsto_sinAreaSeq_even`, `tendsto_cosAreaSeq_even`).
- **Theorem 1.2**: `asympSinArea_odd_rec`, `asympCosArea_odd_rec`,
  `asympSinArea_even_rec`, `asympCosArea_even_rec`.
- **Theorem 1.3**: `asympSinHalfArea_eq_sub`, `asympCosHalfArea_eq_sub` (plus
  `tendsto_sinHalfAreaSeq_eq_sub`, `tendsto_cosHalfAreaSeq_eq_sub`, `asympSinArea_eq_two_mul_sub`,
  `asympCosArea_eq_two_mul_sub`).
- **Corollary 1.4**: `asympSinArea_odd_rec_ge_half`,
  `asympCosArea_odd_rec_ge_half`, `asympSinArea_even_rec_ge_half`, `asympCosArea_even_rec_ge_half`.
- **Section 5.1 Corollary & Section 1 Dombrowski-Dresden Formulas**:
  `asympSinArea_one_eq_asympCosArea_one`, `asympCosArea_one_odd`,
  `asympCosArea_one_mod_four_eq_two`, `asympCosArea_one_mod_four_eq_zero`,
  `asympCosArea_one_odd_rec`, `asympCosArea_one_even_rec`, `asympCosArea_one_val_one`,
  `asympCosArea_two_val_one`, `asympCosArea_three_val_one`, `asympCosArea_four_val_one`.
- **Theorem 1.5**: `asympSinArea_eq_of_even_floor`,
  `asympSinArea_eq_of_odd_floor`, `asympCosArea_eq_of_even_floor`, `asympCosArea_eq_of_odd_floor`
  (with convergence for all $\rho \ge 0$ in `tendsto_sinAreaSeq_of_nonneg` and
  `tendsto_cosAreaSeq_of_nonneg`).
