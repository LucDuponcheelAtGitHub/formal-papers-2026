# Formalization of *Unique decomposition of orders* (`arXiv:2606.10521v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Unique decomposition of orders*
- **Author(s)**: Gaurav Digambar Patil
- **Copyright**: Copyright © 2026 Gaurav Digambar Patil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.10521 (`arXiv:2606.10521v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete Lean 4 formalization of Gaurav Digambar Patil's preprint *Unique decomposition of orders* (`Part1-FTO.tex`, `arXiv:2606.10521v1`). Every definition, lemma, proposition, theorem, corollary, and discussion in Sections 2–4 is formalized inside `namespace Papers.arxiv_2606_10521` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms.

Four minor discrepancies in the compiled source statements (characteristic-zero omission in Lemma 2, inverted negation in Proposition 7, omitted properness/openness hypotheses in Proposition 8, and non-Dedekind base ring in Theorem 8) are documented in [Formalization Notes](#formalization-notes), each accompanied by a formally proved counterexample and the repaired theorem.

## Canonical Carriers

All statements are formulated on canonical shared types:
- Number fields `NumberField K`, rings of integers `𝓞 K` (`NumberField.RingOfIntegers K`), and height-one prime spectra `IsDedekindDomain.HeightOneSpectrum R`.
- Orders `TauCeti.GlobalNumberFields.NumberFieldOrder K`, maximal order `maximalNumberFieldOrder K`, conductor `O.conductor`, contraction `O.conductorContraction`, and index `O.index`.
- Adic completions `AdicCompletion I R` and `p`-adic integers `ℤ_[p]`.
- Ramification indices and inertia degrees `Ideal.ramificationIdx`, `Ideal.inertiaDeg`, `NumberField.primesOverNat`, `NumberField.ramificationIdxNat`, and `NumberField.inertiaDegNat`.
- Primary decompositions `Ideal.IsPrimary`, `Ideal.IsPPrimary`, and `Ideal.exists_isMinimalPrimaryDecomposition`.

## Module Map

| Module | Paper Section (`Part1-FTO.tex`) | Key Declarations (`Papers.arxiv_2606_10521.*`) |
| :--- | :--- | :--- |
| `SubringsAndDedekind.lean` | Sec. 2 (L200–279): Lemmas 1–2, Discussion 1, Propositions 1–2, Theorems 1–2 | `natCard_quotient_span_prime_le`, `natCard_quotient_span_prime_pow`, `isNoetherianRing_of_subring_numberField`, `dimensionLEOne_of_subring_numberField`, `isDedekindDomain_integralClosure_of_subring_numberField`, `iInf_localSubringAt_eq_self`, `localization_integralClosure_eq`, `erratum_lem2_noeth_char_p_counterexample` |
| `OstrowskiOverrings.lean` | Sec. 2 (L280–325): Proposition 3, Proposition 4, Theorem 3, Corollary 1 | `under_ringOfIntegers_injective`, `integralClosure_subring_eq_mul_ringOfIntegers`, `isDedekindDomain_subring_iff_ringOfIntegers_le`, `dedekindOverringOrderIso`, `map_comap_eq_of_isDedekindDomain`, `quotientComapEquivQuotient`, `absNorm_comap_eq_natCard_quotient` |
| `ConductorAndLocalization.lean` | Sec. 3 (L327–475): Lemma 3, `primeFiber`, `S(R)`, conductor, Proposition 7, Theorems 4–5 | `under_integralClosure_surjective`, `mem_primeFiberOK_iff_localSubringAt_le`, `singularPrimes`, `finite_singularPrimes`, `mem_singularPrimes_iff_exists_localSubringAt_lt`, `isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le`, `subringConductor_localization_eq_of_numberField`, `conductor_interRingOfIntegers_eq`, `quotientConductorEquiv`, `quotientIntegralClosureEquiv`, `erratum_conductor_dvr_counterexample` |
| `IrreducibleOrders.lean` | Sec. 3 (L476–580): Irreducible orders, Lemma 5, Lemma 6 (Separation Lemma 1) | `IsIrreducibleDomain`, `IsIrreducibleOrder`, `eq_iInf_singularPrimes_inter_integralClosure`, `orderComponent`, `isIrreducibleOrder_orderComponent`, `isCoprime_conductor_orderComponent`, `conductor_eq_prod_orderComponent`, `index_eq_prod_orderComponent` |
| `FundamentalTheoremOfOrders.lean` | Sec. 3 (L581–633): Lemma 7 (Separation Lemma 2), Discussion 4 (Euclid property), Theorem 6 (Fundamental Theorem of Orders) | `orderInf`, `conductor_eq_mul_of_isCoprime`, `singularPrimesEquivSum`, `localSubringAt_comapSingularPrimeLeft`, `localSubringAt_comapSingularPrimeRight`, `le_or_le_of_isIrreducibleOrder_of_inf_le`, `fundamental_theorem_of_orders`, `cyclotomic4_order_6_witness` |
| `OrderInvariants.lean` | Sec. 4 (L635–675): Relative `e_v, f_v`, `ef(ρ), f(ρ), e(ρ)`, Discussion 5, Lemma 8 | `relRamificationIdx`, `relInertiaDeg`, `efPrime`, `inertiaDegPrime`, `ramificationIdxPrime`, `finrank_adicCompletion_over_padicInt`, `finrank_quotient_span_localizationAtPrime`, `natCard_quotient_span_localizationAtPrime`, `natCard_quotient_primary_of_span_prime` |
| `IrreducibleOrderInvariants.lean` | Sec. 4 (L656–688): Definition 5 and conductor prime-power factorization | `uniqueSingularPrime`, `efOrder`, `inertiaDegOrder`, `ramificationIdxOrder`, `efOrder_eq_sum_primeFiberOK`, `conductor_radical_eq_prod`, `exists_conductor_eq_prod_pow`, `order_eq_of_conductor_eq_of_map_mk_eq` |
| `LocalCompletionBijection.lean` | Sec. 4 (L683–695): Proposition 8 (bijection between irreducible orders and proper open local subrings of `∏_{v ∈ S} 𝓞_{K,v}`) | `CompletionProd`, `diagToCompletionProd`, `IsProperOpenLocalSubring`, `IsIrreducibleOrderWithConductorRadical`, `orderCompletionEmbedding`, `irreducibleOrderEquivProperOpenLocalSubring`, `cyclotomic4_localCompletion_witness`, `erratum_localCompletion_top_not_irreducible`, `erratum_localCompletion_nonOpen_not_order` |
| `FurtwanglerCriterion.lean` | Sec. 4 (L696–734): Theorem 7 (Furtwängler criterion over `ℤ`), non-existence remark, Theorem 8 (relative Furtwängler criterion over `𝓞 J`) | `intAddIdealOrder`, `IsFurtwanglerConductor`, `exists_order_conductor_eq_iff_isFurtwanglerConductor`, `not_exists_order_conductor_mul_prime_quotient_sq`, `IsRelFurtwanglerConductor`, `exists_relOrder_conductor_eq_iff_isRelFurtwanglerConductor`, `exists_counterexample_relFurtwangler_nonDedekind` |

## Building

```bash
lake build
```

## Formalization Notes

All references below are to the compiled LaTeX source `Part1-FTO.tex` of Gaurav Digambar Patil, *Unique decomposition of orders* (`arXiv:2606.10521v1`). Each entry records a statement whose literal wording admits a counterexample, together with a formally verified counterexample and the corresponding repaired theorem proved under standard Lean axioms in `namespace Papers.arxiv_2606_10521`.

---

### 1. Characteristic-Zero Hypothesis in Lemma 2 (`Part1-FTO.tex:231–239`)

- **Compiled statement**: For any integral domain `R` with `|R / pR|` finite, `∀ p ∈ ℙ_ℤ, |R / p^k R| = |R / pR|^k`. (The proof at line 238 also writes `\sum` in place of `\prod` when combining the successive quotient sizes `|p^i R / p^{i+1} R|`.)
- **Issue**: Without assuming `char(R) = 0` (or `(p : R) ≠ 0`), multiplication by `p` need not be injective on `R`. In particular, for the finite field `R = ℤ / pℤ` (`p` prime), `R` is an integral domain with `|R / pR| = p < ∞`, yet `p^2 R = 0 = pR`, so `|R / p^2 R| = p ≠ p^2 = |R / pR|^2`.
- **Counterexample**: `Papers.arxiv_2606_10521.erratum_lem2_noeth_char_p_counterexample` (`SubringsAndDedekind.lean`).
- **Repair**: Assume `[CharZero R]` (which holds for every subring of a number field, the paper's intended setting), proved in `Papers.arxiv_2606_10521.natCard_quotient_span_prime_pow`.

---

### 2. Missing Negation in Proposition 7 (`Part1-FTO.tex:419`)

- **Compiled statement**: Item 3 of Proposition 7 writes: "If `R̄` is a finitely generated module over `R`, then `R_ρ` is integrally closed if and only if `c_R ∈ ρ`. If `Frac(R)` is a number-field, then for any `ρ ∈ M(R)`, `R_ρ` is a DVR if and only if `c_R ⊆ ρ`."
- **Issue**: Both equivalences are missing the negation (`c_R ⊈ ρ`), contradicting the proof immediately above (lines 399–409), which establishes that `R_ρ` is integrally closed (respectively a DVR) if and only if `c_R ⊈ ρ`.
- **Counterexample**: `Papers.arxiv_2606_10521.erratum_conductor_dvr_counterexample` (`ConductorAndLocalization.lean`) verifies both directions fail for `R = ℤ[2i]` inside `CyclotomicField 4 ℚ`: at `ρ₂ = (2, 2i)`, `c_R ∩ R ⊆ ρ₂` yet `R_{ρ₂}` is not a DVR; at `ρ₃ = (3)`, `c_R ∩ R ⊈ ρ₃` yet `R_{ρ₃}` is a DVR.
- **Repair**: `Papers.arxiv_2606_10521.isIntegrallyClosed_localizationAtPrime_iff` and `Papers.arxiv_2606_10521.isDiscreteValuationRing_localizationAtPrime_iff_not_subringConductorContraction_le` prove the exact equivalence with `¬ subringConductorContraction R K ≤ ρ.asIdeal`.

---

### 3. Omitted Properness and Openness Hypotheses in Proposition 8 (`Part1-FTO.tex:689–695`)

- **Compiled statement**: Proposition 8 (*Bijection: Irreducible orders – Local algebras in p-adic extensions*, lines 689–695) asserts a bijection between all "local sub-rings of `∏_{v ∈ S} 𝒪_{K,v}`" and irreducible orders `O ⊊ 𝒪_K` satisfying `√c_O = ∏_{v ∈ S} v`, with inverse `A ↦ A ∩ 𝒪_K` (diagonally).
- **Issue**: Without restricting to *proper* (`A < ⊤`) and *open* (containing a product of positive powers `∏_{v ∈ S} m_v^{a_v}` of the local maximal ideals) local subrings of `∏_{v ∈ S} 𝒪_{K,v}`, the inverse map fails to land in irreducible orders with conductor radical `∏_{v ∈ S} v`:
  1. When `S = {v}` is a singleton, `A = 𝒪_{K,v}` (`⊤`) is itself a local subring, but `A ∩ 𝒪_K = 𝒪_K` is the maximal order, which is not irreducible (`S(𝒪_K) = ∅`).
  2. For `[K : ℚ] ≥ 2`, the localization `ℤ_{(p)}` embedded inside `𝒪_{K,v}` (for `v ∣ p`) is a proper local subring (`A < ⊤`) that is not open; its diagonal contraction `A ∩ 𝒪_K` equals `ℤ`, which does not span `K` over `ℚ` and is therefore not an order in `K`.
- **Counterexamples**: On `K = CyclotomicField 4 ℚ` with a prime `v ∣ 2`, both failures are formally proved in `Papers.arxiv_2606_10521.erratum_localCompletion_top_not_irreducible` and `Papers.arxiv_2606_10521.erratum_localCompletion_nonOpen_not_order` (`LocalCompletionBijection.lean`).
- **Repair**: Restricting to proper open local subrings (`Papers.arxiv_2606_10521.IsProperOpenLocalSubring K S A`) yields the exact bijection `Papers.arxiv_2606_10521.irreducibleOrderEquivProperOpenLocalSubring` (`LocalCompletionBijection.lean`).

---

### 4. Non-Dedekind Base Ring in Theorem 8 (`Part1-FTO.tex:721–733`)

- **Compiled statement**: Theorem 8 (*Classification of conductor ideals of `R`-algebras whose fractional field is some fixed number-field `K`*, lines 721–733) is stated for an arbitrary subring `R` (not required to be Dedekind) using the prime factorization `ρ 𝒪_K = ∏ v^{e_{R,v}}` and the Furtwängler condition on `e_{R,v}, f_{R,v}`.
- **Issue**: When `R` is a non-maximal order (not a Dedekind domain), an `R`-algebra order `O ⊇ R` must have `c_R ⊆ c_O`, so ideals `c` not containing `c_R` cannot occur as conductors of `R`-algebra orders even when they satisfy the stated local `e_{R,v}, f_{R,v}` condition.
- **Counterexample**: `Papers.arxiv_2606_10521.exists_counterexample_relFurtwangler_nonDedekind` (`FurtwanglerCriterion.lean`) constructs `K = CyclotomicField 4 ℚ`, the non-Dedekind base order `R = ℤ + 2 𝒪_K`, and `c = (4) = v^4` (where `v = (1 - i)` is the unique prime above `2`). Here `ρ = v ∩ R` satisfies `ρ 𝒪_K = v^2`, `e_{R,v} = 2`, `f_{R,v} = 1`, and `v(c) = 4 ≢ 1 (mod 2)` (satisfying the stated Furtwängler condition), yet every `R`-algebra order `O` has `2 ∈ c_O` while `2 ∉ c`, so `c_O ≠ c`.
- **Repair**: Restricting the base ring to the ring of integers `R = 𝓞 J` of an intermediate number field `J ⊆ K` restores the full equivalence, proved in `Papers.arxiv_2606_10521.exists_relOrder_conductor_eq_iff_isRelFurtwanglerConductor` (`FurtwanglerCriterion.lean`).
