# Lean 4 Formalization of `arXiv:2605.16974`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The items below record seven mathematical statement discrepancies identified while formalizing Ilia Pirashvili's preprint *"n-ary elliptic groups, rings, and primes in arithmetic progressions"* (`arXiv:2605.16974`, `nary_elliptic_rings.tex`). Each item cites the exact compiled location in the source preprint, describes the discrepancy and its sharp amended form proved in the main modules, and points to a compiling Lean counterexample in [Errata.lean](Papers/arxiv_2605_16974/Errata.lean) (or [ClassGroup.lean](Papers/arxiv_2605_16974/ClassGroup.lean)).

### 1. Ring descent along a basepoint requires absorption (Section 3, lines 539–544)

- **Source statement**: Section 3 asserts that fixing any element `o ∈ A` turns one-step group descent `*ₙᵒ` into a functor `ERₙ → ERₙ₋₁` of `n`-ary elliptic rings.
- **Note**: `(n - 1)`-ary distributivity `(a₁ * ... * a_{n-1} * o) ∘ₙ b = (a₁ ∘ₙ b) * ... * (a_{n-1} ∘ₙ b) * o` holds if and only if `o` is an absorbing element (`∀ b, o ∘ₙ b = o`). On `NEll 3 ℤ`, no absorbing element exists, so distributivity fails for every `o : NEll 3 ℤ` (in particular for `o = ⟨0⟩`, `(descendOp ⟨0⟩ (fun _ ↦ ⟨0⟩)) ∘₃ ⟨1⟩ = ⟨-2⟩ ≠ ⟨-1⟩`).
- **Lean 4 counterexample and formalization**: Disproved for `o = ⟨0⟩` (`erratum1_ring_descent_zero_distrib_fails`) and for all `o : NEll 3 ℤ` (`erratum1_ring_descent_distrib_fails_all`) in [Errata.lean](Papers/arxiv_2605_16974/Errata.lean); equivalence proved in `descendNaryEllipticRing_distrib_iff` and conditional functorial descent constructed in `descendNaryEllipticRing` in [Rings.lean](Papers/arxiv_2605_16974/Rings.lean).

### 2. ACCP factorization into irreducibles (Section 3.3, `pro:factorisation_irred`, lines 831–834)

- **Source statement**: Proposition `pro:factorisation_irred` states unconditionally that every `n`-ary elliptic ring `A` satisfies ACCP and that every element factors into `∘ₙ`-irreducibles.
- **Note**:
  1. ACCP does not hold automatically: `NEll 2 (ℕ → ℤ)` admits the strictly ascending chain of principal ideals `(a₀) < (a₁) < ⋯` for `a_m(k) = if k < m then 0 else -1`.
  2. Even assuming ACCP and no absorbing elements, without `∘ₙ`-cancellativity factorization fails: `NEll 2 (ZMod 18)` is finite (hence satisfies ACCP) and has no absorbing elements (`1 - 3x ≠ 0` in `ZMod 18`), yet has zero `∘₂`-irreducible elements, while the non-unit `⟨9⟩` satisfies `⟨9⟩ ∘₂ ⟨9⟩ = ⟨9⟩` and admits no factorization into irreducibles.
  3. Even assuming both ACCP and `∘ₙ`-cancellativity, an absorbing element cannot factor into irreducibles: `NEll 2 ℚ` is `∘₂`-cancellative and satisfies ACCP (its only principal ideals are `⊤` and `(⟨1/3⟩)`), yet it has no irreducibles and `⟨1/3⟩` admits no factorization. In addition, general elements require a leading `∘ₙ`-unit factor when `(u) = ⊤` is an empty product of irreducibles.
- **Lean 4 counterexample and formalization**: Disproved across all three families in `erratum2_not_satisfiesACCP_fun_int`, `erratum2_zmod18_accp_no_abs_no_irred`, and `erratum2_rat_cancellative_accp_no_irred` in [Errata.lean](Papers/arxiv_2605_16974/Errata.lean); repaired in `exists_irred_prod_of_accp_nonunit` and `exists_unit_mul_irred_prod_of_accp` in [Rings.lean](Papers/arxiv_2605_16974/Rings.lean).

### 3. Prime vs. irreducible for absorbing and unit-associated elements (Section 3.4, lines 871–874; Section 9.2, lines 2210–2216)

- **Source statement**: Section 3.4 states that in any `∘ₙ`-cancellative `n`-ary elliptic ring, every `∘ₙ`-prime is `∘ₙ`-irreducible; Section 9.2 Corollary states without a non-absorbing or associate qualification that for any `p ∈ NEll n ℤ[1/(n+1)]`, `(i)` `p` is `∘ₙ`-irreducible iff `(ii)` `p` is `∘ₙ`-prime iff `(iii)` `Σₙ(p)` is a rational prime not dividing `n + 1`.
- **Note**:
  1. An absorbing element `z` generates the prime ideal `(z) = {z}` in any cancellative ring with zero divisors absent off `z`, so `z` is `∘ₙ`-prime yet satisfies `z = z ∘ₙ z` with `z` a non-unit and is therefore not `∘ₙ`-irreducible. Concrete witnesses are `⟨1/3⟩ : NEll 2 ℚ` and `zeroElem n (IntLoc n) (isUnit_intLoc n)` in `NEll n ℤ[1/(n+1)]`.
  2. In `NEll 2 ℤ[1/3]`, `3` is a unit, so `p` with `Σ₂(p) = 15 = 3 * 5` is both `∘₂`-irreducible and `∘₂`-prime, even though `15` is associated in `ℤ[1/3]` to the prime `5` rather than equal to a rational prime.
- **Lean 4 counterexample and formalization**: Disproved in `erratum3_rat_absorbing_prime_not_irreducible`, `erratum3_intLoc_zeroElem_prime_not_irreducible`, and `erratum3_intLoc_prime_norm_not_nat_prime` in [Errata.lean](Papers/arxiv_2605_16974/Errata.lean); repaired with `¬ IsAbsorbing n p` in `IsNaryPrime.isNaryIrreducible` ([Rings.lean](Papers/arxiv_2605_16974/Rings.lean)) and with `sigmaVal n p ≠ 0` and `Associated (sigmaVal n p) (q : IntLoc n)` in `isNaryIrreducible_iff_isNaryPrime_iff_associated_prime_intLoc` ([LocalizationZ.lean](Papers/arxiv_2605_16974/LocalizationZ.lean)).

### 4. Injectivity of `Σₙ` requires regularity of `n + 1` (Section 4.4, `lem:sigma_image`, lines 1022–1025)

- **Source statement**: Lemma `lem:sigma_image` states that if `n + 1 ≠ 0` in `R`, then `Σₙ : NEll n R → R` is injective with image `1 + (n + 1)R`.
- **Note**: Over a commutative ring with zero divisors, `(n + 1 : R) ≠ 0` does not ensure `(n + 1) * (a - b) = 0 → a = b`; this requires `n + 1` to be a non-zero-divisor (`IsSMulRegular R (n + 1)`). For `R = ZMod 6` and `n = 2`, `(2 + 1 : ZMod 6) = 3 ≠ 0`, yet `Σ₂(⟨0⟩) = 1 = Σ₂(⟨2⟩)`.
- **Lean 4 counterexample and formalization**: Disproved in `erratum4_sigmaVal_not_injective_zmod6` ([Errata.lean](Papers/arxiv_2605_16974/Errata.lean)); repaired in `sigmaVal_injective` ([StandardRing.lean](Papers/arxiv_2605_16974/StandardRing.lean)).

### 5. Localization compatibility requires `T ⊆ im(Σₙ)` (Section 4.5, lines 1097–1101)

- **Source statement**: Section 4.5 states that for any ring `R` and classically multiplicatively closed subset `T ⊆ R`, `NEll n (T⁻¹ R) ≅ T⁻¹ NEll n R`.
- **Note**: A classical multiplicative submonoid `T ⊆ (R, *, 1)` is generally neither closed under `∘ₙ` nor contains the `∘ₙ`-identity `0` (for `R = ℤ`, `n = 2`, `T = Submonoid.powers 3`, `3 ∘₂ 3 = -21 ∉ T` and `1 ≠ 0`). Furthermore, `NEll 2 (Localization.Away 3)` contains an absorbing element `1/3`, whereas for every `∘₂`-submonoid `U` of `(NEll 2 ℤ, ∘₂, ⟨0⟩)`, every element of `U` has norm `≡ 1 (mod 3)`, so `3` remains a non-unit in `Localization (sigmaImageSubmonoid 2 ℤ U)` and `Localization U` has no absorbing element. Thus `NEll 2 (ℤ[1/3])` is not isomorphic to `U⁻¹ NEll 2 ℤ` for any `∘₂`-submonoid `U`.
- **Lean 4 counterexample and formalization**: Disproved in `erratum5_powers_three_not_closed_under_circ` and `erratum5_no_equiv_localization_int_circ_to_intLoc3` ([Errata.lean](Papers/arxiv_2605_16974/Errata.lean)); repaired for submonoids `T ⊆ im(Σₙ)` with `U = Σₙ⁻¹(T)` in `localization_naryEllipticRingEquiv` ([StandardRing.lean](Papers/arxiv_2605_16974/StandardRing.lean)).

### 6. Characterization of `∘ₙ`-primes in `NEll n ℤ` (Section 7.2, `thm:main`, lines 1623–1642)

- **Source statement**: Sentence 1 of Theorem `thm:main` (line 1624) writes that the `∘ₙ`-primes are the classical primes `p ∈ ℤ` with `|Σₙ(p)| ≡ ±1 (mod n + 1)`, and lines 1640–1641 of the proof identify the `∘ₙ`-primes in `NEll n ℤ` with the classical primes `q ≡ ±1 (mod n + 1)`.
- **Note**: As established earlier in Proposition `prop:prime_iff`, `p ∈ NEll n ℤ` is `∘ₙ`-prime if and only if `|Σₙ(p)| = |1 - (n + 1)p|` is a classical prime (in which case `|Σₙ(p)| ≡ ±1 (mod n + 1)` holds automatically), not `p` itself. For `n = 4`: `⟨4⟩` is `∘₄`-prime (`|Σ₄(4)| = 19` is prime) even though `4` is composite, whereas classical primes `3` and `11` (`11 ≡ 1 [MOD 5]`) fail `IsNaryPrime 4` because `|Σ₄(3)| = 14` and `|Σ₄(11)| = 54` are composite.
- **Lean 4 counterexample and formalization**: Disproved in `erratum6_naryPrime_not_nat_prime_four` and `erratum6_nat_prime_not_naryPrime_three_and_eleven` ([Errata.lean](Papers/arxiv_2605_16974/Errata.lean)); the equivalence `infinite_isNaryPrime_iff_dirichlet_pm_one` and unconditional infinitude results hold for `IsNaryPrime` via `|Σₙ(p)|` in [ArithmeticZ.lean](Papers/arxiv_2605_16974/ArithmeticZ.lean).

### 7. Class group generators and nonemptiness in ideal factorization (Section 8.1–8.3, lines 1692–1819)

- **Source statement**: Section 8.1 (lines 1701–1713) defines the subgroup `P̄ₙ ⊆ Fₙ` to be generated solely by prime elements `[p]` with `p ∤ n + 1` and `p ≡ ±1 (mod n + 1)`, and sets `Clₙ(ℤ) := Fₙ / P̄ₙ`; Section 8.2 (`prop:class_group_computation`) identifies this quotient with `(ℤ/(n + 1)ℤ)ˣ / {±1}` of order `φ(n + 1)/2`; Section 8.3 asserts that `J(m)` is principal iff `[J(m)] = 0` in `Clₙ(ℤ)` and states in part `(i)` that every `n`-ary ideal `I ⊆ NEll n ℤ` factors uniquely as a product `J(p₁)^{e₁} ⋯ J(pₖ)^{eₖ}` with `pᵢ ∤ n + 1`.
- **Note**:
  1. When `(ℤ/(n + 1)ℤ)ˣ ≠ {±1}` (e.g. `n = 4`), composite integers `m ≡ ±1 (mod n + 1)` built from primes outside `{±1}` produce principal ideals whose class is missed by prime-only generators: for `n = 4`, `J((6)) = (⟨-1⟩)` is principal (`Σ₄(-1) = 6 = 2 * 3`), so `[2] + [3] ∈ ker(ψ)`, yet `[2] + [3] ∉ principalSubgroup 4`. Consequently, `EllipticClassGroup 4` is infinite (hence not isomorphic to `(ZMod 5)ˣ / {±1}`), and `[J((6))] ≠ 0` in `EllipticClassGroup 4`. Generating instead by all positive integers `m ≡ ±1 (mod n + 1)` coprime to `n + 1` (equivalently all `|Σₙ(a)|`) makes `repairedPrincipalSubgroup n = ker(ψ)` and yields the isomorphism with `(ℤ/(n + 1)ℤ)ˣ / {±1}`.
  2. In Section 8.3 `(i)`, nonemptiness of `I` is needed: the empty ideal `⊥` cannot equal any finite product of nonempty lifts `J((p))`.
- **Lean 4 counterexample and formalization**: Disproved in `two_add_three_mem_ker_classGroupHom_four`, `two_add_three_notMem_principalSubgroup_four`, and `not_finite_ellipticClassGroup_four` ([ClassGroup.lean](Papers/arxiv_2605_16974/ClassGroup.lean)) as well as `erratum7_no_classGroup_equiv_four`, `erratum7_liftIdeal_six_principal_class_nonzero_four`, and `erratum7_bot_ideal_not_prod_liftIdeal_primes` ([Errata.lean](Papers/arxiv_2605_16974/Errata.lean)); repaired in `RepairedClassGroup`, `repairedClassGroupEquiv`, `card_repairedClassGroup`, `liftIdeal_int_isPrincipal_iff_class_eq_zero`, and `liftIdeal_int_factorization_exists` in [ClassGroup.lean](Papers/arxiv_2605_16974/ClassGroup.lean).

## Source & Attribution

- **Title**: *n-ary elliptic groups, rings, and primes in arithmetic progressions*
- **Author(s)**: Ilia Pirashvili
- **Copyright**: Copyright © 2026 Ilia Pirashvili (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.16974 (`arXiv:2605.16974v1`); arXiv math.RA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ilia Pirashvili's preprint *"n-ary elliptic groups, rings, and primes in arithmetic progressions"* (`arXiv:2605.16974`, Sections 1–9). Every mathematical definition, lemma, proposition, theorem, and corollary across Sections 2–9 is formalized, with the seven statement discrepancies found during formalization documented in `## Formalization Notes`, formally disproved on concrete carriers in `Papers/arxiv_2605_16974/Errata.lean`, and proved in sharp amended form in the main modules.

## Module Structure

| Module | Sections covered | Principal contents |
|:--- |:--- |:--- |
| [Papers/arxiv_2605_16974.lean](Papers/arxiv_2605_16974/) | Umbrella | Re-exports all eight modules of the formalization |
| [Groups.lean](Papers/arxiv_2605_16974/Groups.lean) | Section 2 | `NaryEllipticGroup` (EG1–EG3), morphisms/equivalences, `NEllGroup`, one-step & iterated descent (`descendOp`, `iterDescendOp`), and `descendedAddCommGroup` |
| [Rings.lean](Papers/arxiv_2605_16974/Rings.lean) | Section 3 | `NaryEllipticRing`, conditional ring descent (`descendNaryEllipticRing`), `NaryEllipticIdeal`, `IdealCongruenceRel` & `QuotientRing`, `IsNaryCancellative`, `SatisfiesACCP` factorization, primes, irreducibles, maximal ideals, and `IsNaryField` |
| [StandardRing.lean](Papers/arxiv_2605_16974/StandardRing.lean) | Sections 4–5 | `NEll n R`, parametric classification `ParamNEll` (`λ * r = n + 1`), dual ring, norm `sigmaVal`/`sigmaHom`, degenerate `n + 1 = 0` equivalence, product & sharp `∘ₙ`-localization isomorphisms, `liftIdeal` (`J`), and arithmetic of `NEll n R` |
| [ArithmeticZ.lean](Papers/arxiv_2605_16974/ArithmeticZ.lean) | Sections 6–7 | `NEll n ℤ`, sharpness (`0` sole unit), `∘ₙ`-primes vs rational primes, Euclid's theorem for `∘ₙ`-irreducibles, equivalence of infinitely many `∘ₙ`-primes with Dirichlet's theorem for `±1 + (n + 1)ℤ`, unconditional infinitude via Dirichlet, and unique factorization iff `n ∈ {2, 3, 5}` |
| [ClassGroup.lean](Papers/arxiv_2605_16974/ClassGroup.lean) | Section 8 | Ideal monoid `idealMonoid`, fractional group `FractionalGroup`, prime-generated `EllipticClassGroup` vs repaired `RepairedClassGroup ≃+ Additive ((ZMod (n + 1))ˣ ⧸ {±1})`, order `φ(n + 1) / 2`, triviality iff `n ∈ {2, 3, 5}`, and Dedekind-style unique factorization of nonempty `n`-ary ideals |
| [Invertible.lean](Papers/arxiv_2605_16974/Invertible.lean) | Section 9.1 | The invertible case `IsUnit ((n + 1 : ℕ) : R)`: `naryKernel`, First Isomorphism Theorem (`firstIsoEquiv`), `quotientLiftIdealEquiv`, `sigmaNormMulEquiv`, `IsIdealCancellative`/`IsIdealField`, `∘ₙ`-inverses, `TFAE` field characterization, and maximal implies prime |
| [LocalizationZ.lean](Papers/arxiv_2605_16974/LocalizationZ.lean) | Section 9.2 | `NEll n ℤ[1/(n+1)]`: classification of `∘ₙ`-irreducibles and `∘ₙ`-primes for non-absorbing elements, PID property, unique factorization, Euclid's infinitude of `∘ₙ`-primes, and integrality criteria vs Dirichlet's theorem |
| [Errata.lean](Papers/arxiv_2605_16974/Errata.lean) | Sections 3–9 | Compiling counterexamples on concrete mathematical carriers for the statement discrepancies documented in `## Formalization Notes` |
