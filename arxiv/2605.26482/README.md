# Connected components of the ranges of twisted divisor functions on number fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sophie Zhu's preprint *Connected components of the ranges of twisted divisor functions on number fields* (`arXiv:2605.26482v1`, dated 2026-05-26).

## Source & Attribution

- **Title**: *Connected components of the ranges of twisted divisor functions on number fields*
- **Author(s)**: Sophie Zhu
- **Copyright**: Copyright © 2026 Sophie Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26482v1 (`arXiv:2605.26482v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all compiled definitions, lemmas, and main theorems across Sections 1–6 of `main.tex` (strictly pre-`\end{document}` and excluding uncompiled `\begin{comment}` blocks). Following Section 1 of the preprint, `\N = \Z_{>0}`, so moduli `m`, lower-bound thresholds `N`, and realized finite component counts satisfy `0 < m`, `0 < N`, and `0 < c < \top`. The two unbundled numerical illustrations in Section 1 (`duluth_graphic_mod1.png`, `duluth_graphic_mod5.png`) serve as motivating examples outside the numbered theorem sequence.
- **Namespace & Umbrella**: All declarations live in `namespace Papers.arxiv_2605_26482` and are re-exported by [Papers/arxiv_2605_26482.lean](Papers/arxiv_2605_26482/).

## Module Map

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1 | [Defs.lean](Papers/arxiv_2605_26482/Defs.lean) | `idealDivisorSum`, `connectedComponentCount`, `IsRealCharacter`, `natDivisorSum`, `primeCounting`, `primeCountingCoprime`, rational ideal bridge, interval & partition component-counting lemmas |
| Section 2 (Lemma 2.1, Def. 2.2, Lemma 2.3, Def. 2.4) | [FinitenessSetup.lean](Papers/arxiv_2605_26482/FinitenessSetup.lean) | `primeOrder`, `badPrimeIndices`, `coprimeFromIdeals`, `adj_ideal` (via Chebotarev density), `tailZeta`, `coprimeTailZeta`, `exists_finite_coprimeTailZeta_lt`, `finitenessThreshold` |
| Section 2 (prime powers) | [PrimePower.lean](Papers/arxiv_2605_26482/PrimePower.lean) | `primePowerSum`, `primePowerLimit`, `primePowerValue`, geometric closed forms, limits, ratio monotonicity, `idealDivisorSumReal_primeIdealPow` |
| Section 2 (Lemma 2.5) | [FinitenessThreshold.lean](Papers/arxiv_2605_26482/FinitenessThreshold.lean) | `finitenessLowerEndpoint`, `finitenessUpperEndpoint`, `closure_coprimeFromIdeals_threshold` |
| Section 2 (Lemmas 2.6–2.7, Theorem 1.2) | [Finiteness.lean](Papers/arxiv_2605_26482/Finiteness.lean) | `closure_coprimeFromIdeals_pred`, `biUnion_primePower_Icc`, `enatCard_connectedComponents_biUnion_primePower_Icc_of_chi_re_eq_one`, `connectedComponentCount_lt_top_of_isRealCharacter` |
| Section 3 (complex finiteness over `ℚ`) | [ComplexRatFiniteness.lean](Papers/arxiv_2605_26482/ComplexRatFiniteness.lean) | `connectedComponentCount_lt_top_of_rat` for all complex Dirichlet characters `χ` and `r > 1` |
| Section 3 (Lemma 3.1, Theorems 1.3–1.4) | [Range.lean](Papers/arxiv_2605_26482/Range.lean) | `rangeEll`, `rangeThresholdIndex`, `rangeModulus`, `range_clemma`, `range_c1`, `range_c2` |
| Section 4 (Lemma 4.1, Theorem 1.5) | [LowerBoundRat.lean](Papers/arxiv_2605_26482/LowerBoundRat.lean) | `rpow_inv_gt_tsum_tail`, `odd_rpow_inv_gt_tsum_tail`, `two_pow_primeCountingCoprime_le_connectedComponentCount_rat` |
| Section 5 (Theorem 1.6) | [LowerBoundGalois.lean](Papers/arxiv_2605_26482/LowerBoundGalois.lean) | `idealNormCount`, `idealPrimeNormCount`, `divisorNormCount`, `thresholdH`, `prod_idealPrimeNormCount_add_one_le_connectedComponentCount`, `divisorTupleCount`, `approxThresholdH`, `log_connectedComponentCount_gt`, `unbounded_connectedComponentCount_of_isGalois` |
| Section 6 (Theorem 1.7) | [FixedDegreeUnbounded.lean](Papers/arxiv_2605_26482/FixedDegreeUnbounded.lean) | `IsMightyNorm`, `enatCard_ge_succ_of_isMightyNorm`, `exists_prime_seq_for_mighty_norms`, `exists_numberField_splits_and_inert`, `unbounded_connectedComponentCount_of_finrank_eq` |

## Key Formalized Results

- **Definition 1.1 (`idealDivisorSum`, `connectedComponentCount`, `IsRealCharacter`)**: Formalized on nonzero integral ideals `(Ideal (𝓞 K))⁰` of an arbitrary `NumberField K` and Dirichlet characters `χ : DirichletCharacter ℂ m`.
- **Theorem 1.2 (`connectedComponentCount_lt_top_of_isRealCharacter`)**: For every `r > 1`, number field `K`, and real Dirichlet character `χ`, `connectedComponentCount (r : ℂ) K χ < ⊤`.
- **Lemma 3.1 (`range_clemma`)**: For `r > 1` and `i ≥ rangeThresholdIndex r`, the component count for the principal character modulo `rangeModulus r i` equals `Nat.ceil (Real.logb (p_ℓ ^ (-r)) ((tailZeta ℚ i r - 1) / (tailZeta ℚ i r - p_ℓ ^ (-r))))`, is non-decreasing, and is unbounded.
- **Theorem 1.3 (`range_c1`)**: For every `r > 1`, there exists `N > 0` such that every integer `n ≥ N` occurs as `connectedComponentCount (r : ℂ) ℚ χ` for some positive modulus `m` and character `χ : DirichletCharacter ℂ m`.
- **Theorem 1.4 (`range_c2`)**: For every `r > 4`, the set of realized component counts `{connectedComponentCount (r : ℂ) ℚ χ}` equals `{c : ℕ∞ | 0 < c ∧ c < ⊤}`, using `connectedComponentCount_lt_top_of_rat` for the upper finiteness inclusion.
- **Theorem 1.5 (`two_pow_primeCountingCoprime_le_connectedComponentCount_rat`)**: For `r ≥ 3` and any character `χ : DirichletCharacter ℂ m`, `2 ^ (primeCountingCoprime m (2 * r - 2) - δ_m) ≤ connectedComponentCount (r : ℂ) ℚ χ` where `δ_m = 0` if `Even m` and `1` otherwise.
- **Theorem 1.6 (`log_connectedComponentCount_gt`)**: For every finite Galois extension `K / ℚ` and `ε > 0`, there exist `μ, r₀ > 0` such that for all `r > r₀`, `C_{r, K} < ⊤` and `μ * (r ^ (1 / (1 + ε)) / Real.log r) < Real.log (C_{r, K}).toNat`.
- **Theorem 1.7 (`unbounded_connectedComponentCount_of_finrank_eq`)**: For every `r > 1`, integer `s ≥ 2`, and `M : ℕ`, there exists a number field `K / ℚ` of degree `s` with `(M : ℕ∞) < connectedComponentCount (r : ℂ) K 1`.
