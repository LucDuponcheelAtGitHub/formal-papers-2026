# Carlet's Cyclic-Additive Conjecture for the Kasami Monomials

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Carlet's cyclic-additive conjecture for the Kasami monomials* by Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda (`arXiv:2610.07905`, source `conjecture-proof-v3.tex`).

## Formalization Notes

Source: Gábor P. Nagy, Douglas S. McNeil, and Attila Vajda, *Carlet's cyclic-additive conjecture for the Kasami monomials*, `arXiv:2610.07905` (`conjecture-proof-v3.tex`).

None.

## Source & Attribution

- **Title**: *Carlet's cyclic-additive conjecture for the Kasami monomials*
- **Author(s)**: Gábor P. Nagy, Douglas S. McNeil, Attila Vajda
- **Copyright**: Copyright © 2026 Gábor P. Nagy, Douglas S. McNeil, Attila Vajda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.07905 (`arXiv:2610.07905v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary in `conjecture-proof-v3.tex` (`arXiv:2610.07905`, Sections 1–9), including self-contained proofs of the cited half-size property of the Kasami derivative image and the Dillon–Kashyap multiplicative phase formula, is formalized in `namespace Papers.arxiv_2610_07905` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no unproved conjecture hypotheses.

## Main Results

- `Papers.arxiv_2610_07905.kasamiTripleCount_eq_two_pow` (Section 1.3, Main Theorem): for any finite field `K` of characteristic two with `Fintype.card K = 2 ^ n`, any `k : ℕ` with `Nat.Coprime k n`, and all distinct nonzero `v₁, v₂ : K`, the solution count `kasamiTripleCount k v₁ v₂` of `v₁ * x + v₂ * y + (v₁ + v₂) * z = 0` on `(kasamiDerivSet K k)³` equals `2 ^ (2 * n - 3)`.
- `Papers.arxiv_2610_07905.isSingerCyclicAdditiveDiffSet_kasamiDerivSet`: `kasamiDerivSet K k` is a cyclic-additive difference set with Singer-like parameters at degree `n`.
- `Papers.arxiv_2610_07905.two_mul_ncard_kasamiDerivSet_eq_card` (Section 2): half-size identity `2 * (kasamiDerivSet K k).ncard = Fintype.card K` for `1 ≤ k < n` and `Nat.Coprime k n`.
- `Papers.arxiv_2610_07905.kasamiSignTransform_eq_gaussSum_div` and `Papers.arxiv_2610_07905.two_mul_walshCoeff_kasamiDerivSet_eq` (Section 6): multiplicative phase formula and all-character Walsh formula for `kasamiDerivSet K k`.
- `Papers.arxiv_2610_07905.phaseTripleSum_cube_eq_twistedRootCount` (Section 7): phase-to-root-count identity expressing the Walsh phase triple sum at cube slopes in terms of twisted root counts `twistedRootCount D u v A B`.
- `Papers.arxiv_2610_07905.rootEqSolvable_of_kasami_params` and `Papers.arxiv_2610_07905.FermatCubic.twisted_root_equation` (Section 8): twisted root equation on the projective Fermat cubic `X³ + Y³ + Z³ = 0` and root existence in both odd and even dimensions.
- `Papers.arxiv_2610_07905.slopeCount_kasamiDerivSet_eq_card_sq_div_eight`, `Papers.arxiv_2610_07905.walshPhaseTripleSum_kasamiDerivSet_eq_zero`, and `Papers.arxiv_2610_07905.twistedRootCount_eq_one_of_normalized` (Section 9): normalized slope-form rigidity, vanishing of the Fourier correction, and exact unit root counts on every twisted fibre.

## Module Structure

- `Papers/arxiv_2610_07905/Defs.lean`: statement-level definitions, trace additive character properties in characteristic two, parameter reduction modulo `n`, Frobenius complement transport, Walsh triple-count and slope-average formulas, parameter/coefficient normalization, and average-forcing rigidity.
- `Papers/arxiv_2610_07905/HalfSize.lean`: sign function and multiplicative transform, partial Frobenius sums, Artin–Schreier parametrization, and half-size of `kasamiDerivSet K k`.
- `Papers/arxiv_2610_07905/TwistedRootCount.lean`: characteristic-two Gauss sums, multiplicative Fourier inversion, closed-form Walsh transform, Parseval/symmetrization identities, Weil sums, and phase-to-root-count theorems.
- `Papers/arxiv_2610_07905/PhaseFormula.lean`: Dickson-polynomial invariance over `AlgebraicClosure K`, Jacobi-sum evaluation, the Dillon–Kashyap multiplicative phase formula, and the all-character Walsh formula.
- `Papers/arxiv_2610_07905/FermatCubic.lean`: projective Fermat cubic `X³ + Y³ + Z³ = 0` in characteristic two, group structure via equivalence with the nonsingular Weierstrass curve `y² + y = x³ + 1`, base-change functoriality, and projective Hessian addition formulas.
- `Papers/arxiv_2610_07905/FermatFrobenius.lean`: affine Hessian addition laws, `3`-torsion characterization, Frobenius endomorphism `π` with `π² = [-2]`, odd-dimension rational kernel triviality, and even-dimension `ℤ[π]` factorization, annihilator, and explicit degree-three quotient coordinates.
- `Papers/arxiv_2610_07905/RootExistence.lean`: incidence map `Φ_k`, Frobenius twist non-degeneracy, the twisted root equation, and root existence (`RootEqSolvable m K`) in odd and even dimensions.
- `Papers/arxiv_2610_07905/MainTheorem.lean`: normalized slope-form theorem, vanishing of the Fourier correction, exactness of twisted root counts, the main Kasami triple-count theorem, and concrete specializations over `GaloisField 2 3`, `GaloisField 2 4`, and `GaloisField 2 6`.
- `Papers/arxiv_2610_07905.lean`: top-level umbrella module re-exporting all modules above.
