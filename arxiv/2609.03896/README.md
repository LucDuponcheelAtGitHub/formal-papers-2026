# The Prime Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Michael T. M. Emmerich, *The Prime Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic* (`arXiv:2609.03896v1`), proved under standard Lean axioms.

## Source & Attribution

- **Title**: *The Prime Clockwork: A Dynamic Representation of Modular and Multiplicative Arithmetic*
- **Author(s)**: Michael T. M. Emmerich
- **Copyright**: Copyright © 2026 Michael T. M. Emmerich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.03896 (`arXiv:2609.03896v1`); arXiv math.HO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and appendix constructions in `arXiv:2609.03896v1` (Sections 2–5 and Appendices A–B) are formalized in `namespace Papers.arxiv_2609_03896` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 (`sec:recursive-primes`) & Appendix A (`app:python`) | [`Papers/arxiv_2609_03896/BasicClockwork.lean`](Papers/arxiv_2609_03896/BasicClockwork.lean) | Two-hand carry step `twoHandStep`, trajectories `(R_p(n), M_p(n))`, Euclidean identity `n = p * M_p(n) + R_p(n)`, recursive valuation readout `valuationReadout` (and equivalence with `n.factorization p` and the divisibility-depth sum), division-free online growth `OnlineClockwork`, `smaller_prime_factor`, and `prime_discovery_iff`. |
| Section 3.1 (`sec:grand-cycles`) | [`Papers/arxiv_2609_03896/GrandCycle.lean`](Papers/arxiv_2609_03896/GrandCycle.lean) | Prime-clock rotation bijectivity (`prime_clock_rotation_bijective`), zero-product lemma (`clock_zero_product`), Cartesian-product grand-cycle orbit bijectivity and exact period `P_k = p_1 ⋯ p_k` (`grandCycle_bijective`, `grandCycle_first_return`), non-ringing survivor count `∏_{j=1}^k (p_j - 1)` (`grandCycle_survivors_card`), and Chinese remainder ring isomorphism `ZMod P_k ≃+* ∏_j ZMod p_j` (`clockCrtRingEquiv`). |
| Sections 3.2 & 3.3 (`sec:factorized-generation`, `sec:clock-fta`, `sec:elementary`) | [`Papers/arxiv_2609_03896/UniqueFactorization.lean`](Papers/arxiv_2609_03896/UniqueFactorization.lean) | Primewise valuation additivity (`valuationReadout_mul`), non-repetition of valuation rows (`valuationVector_injective`), synthesis map `synthesizeNat`, fundamental theorem of arithmetic and bijection `{n : ℕ // 0 < n} ≃ (Nat.Primes →₀ ℕ)` (`clock_fundamental_theorem_of_arithmetic`, `posNatEquivValuationVector`), divisibility/gcd/lcm in valuation coordinates, perfect-power sublattices and irrationality of `√2`, Euler's totient grand-cycle formula (`totient_eq_grandCycle_ratio`), Bézout's identity (`bezout_from_clockwork`), and global reconstruction of hidden clock hands. |
| Section 4 | [`Papers/arxiv_2609_03896/RationalClockwork.lean`](Papers/arxiv_2609_03896/RationalClockwork.lean) | Equivalence relation on positive integer pairs and signed valuation vectors `pairValuationVector`, group isomorphism `Additive PosRat ≃+ (Nat.Primes →₀ ℤ)` (`posRatAddEquivValuationVector`), rational seconds residues `rationalResidue`, rational-step permutations `rationalStepPerm`, local residue additivity, and the obstruction `ν_p(x) < 0 ↔ p ∣ x.den` (`ratValuationVector_neg_iff_den_dvd`). |
| Section 5 (`sec:natural-boundary`) | [`Papers/arxiv_2609_03896/AlgebraicBoundary.lean`](Papers/arxiv_2609_03896/AlgebraicBoundary.lean) | Rational valuation levels `𝒢` (`RationalValuationReach`), coordinate map `realRatValuation`, characterization `x ∈ 𝒢 ↔ ∃ N ≥ 1, x^N ∈ ℚ_{>0}` (`mem_RationalValuationReach_iff`), concrete witnesses (`√2`, `12^{1/3}`, `√(3/5)`), and natural algebraic boundary showing `1 + √2 ∉ 𝒢` and `Real.goldenRatio ∉ 𝒢`. |
| Appendix B (`app:complex`) | [`Papers/arxiv_2609_03896/ComplexEmbedding.lean`](Papers/arxiv_2609_03896/ComplexEmbedding.lean) | Continuous unit clock `unitClock`, complex prime clocks `complexPrimeClock`, continuous prime-discovery characterization (`continuous_prime_discovery_iff`), derivative and constant tangential speed `2π` (`norm_deriv_complexPrimeClock`), and lifted cone curves `liftedClockCurve` on `x^2 + y^2 = h^2`. |
| Top-level export | [`Papers/arxiv_2609_03896.lean`](Papers/arxiv_2609_03896/) | Re-exports all modules of the formalization. |
