# Formalization of *On the Frobenius Number of Quotients of Numerical Semigroups* (`arXiv:2607.23076`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Feihu Liu's *"On the Frobenius Number of Quotients of Numerical
Semigroups"* (`arXiv:2607.23076`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Formalization Notes

Source file verified: `FNQuotientNoExist.tex` (`arXiv:2607.23076`,
dated 2026-07-25; no separate version number is recorded in the staged metadata).

No mathematical discrepancies requiring statement repair were found across the compiled
definitions, lemmas, propositions, theorems, corollaries, and examples of
`FNQuotientNoExist.tex`. Every compiled mathematical result is formalized directly under its
stated hypotheses in `Papers/arxiv_2607_23076/`.

### Minor Formalization Notes (Non-Formalization notes)

- **Integer vs. natural-number subtraction and division**: Several formulas in the paper write
  rational-looking expressions such as `(F - ω_p(S)) / p`, `(ab - (k - 1)a - 2b) / p`, and
  `(a^2 - (I_p(r) + 1)a - (J_p(r) + 1)) / p` for exact nonnegative integer quotients. In Lean 4,
  each corresponding theorem (`numericalFrobenius_quotientBy_eq`, `consecutiveQuotFrob_eq_sub_div`,
  `prop_explicit_branch`, `consecutiveQuotFrob_exact_formula`) explicitly proves the
  non-underflow inequality and exact divisibility by `p` alongside the `ℕ` division equality, and
  `twoGenQuotFrob_coe_eq_numericalFrobenius` / `consecutiveQuotFrob_coe_eq_numericalFrobenius`
  certify that casting the `ℕ`-valued Frobenius number back to `ℤ` agrees with
  `AddSubmonoid.numericalFrobenius` on the intended domain.
- **Proposition `prop:explicit-branch` parity hypothesis**: The source text states "Let $p > 2$
  be an odd integer", while the proof in Section 3 only uses $p > 2$ and
  $2 \le k \le \frac{p + 1}{2}$ (which forces $2k \le p + 1$, hence $p - k \ge k - 1 > k - 2$,
  and $k + 1 \le \frac{p + 3}{2} \le p$). Thus `prop_explicit_branch` generalizes slightly by
  omitting the unused oddness assumption on `p`.
- **Remark in Section 4.2**: The remark after the proof of Theorem `thm:main` notes that for a
  fixed odd prime `p`, Proposition `prop:explicit-branch` produces `(p - 1) / 2` distinct branch
  polynomials `twoGenBranchPhi p k` (`2 ≤ k ≤ (p + 1) / 2`), each occurring infinitely often via
  `exists_approx_paramSetA_seq`; this is explicitly used inside the proof of
  `no_poly_relation_twoGen`.

## Source & Attribution

- **Title**: *On the Frobenius Number of Quotients of Numerical Semigroups*
- **Author(s)**: Feihu Liu
- **Copyright**: Copyright © 2026 Feihu Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.23076 (`arXiv:2607.23076v1`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Staged source**: `FNQuotientNoExist.tex` (`arXiv:2607.23076`,
  dated 2026-07-25; no separate arXiv version suffix is recorded in the local source metadata).
- **Canonical shared carriers**:
  - Numerical semigroups, gaps, Frobenius number, conductor, and symmetry:
    `AddSubmonoid ℕ`, `AddSubmonoid.IsNumericalSemigroup`, `AddSubmonoid.numericalFrobenius`,
    `AddSubmonoid.numericalGaps`, `AddSubmonoid.IsSymmetricNumerical`
    (`TauCeti.NumberTheory.NumericalSemigroup.Basic`,
    `PaperLib.NumberTheory.NumericalSemigroup.Apery`,
    `PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup`).
  - Affine Zariski topology, vanishing ideals, and Zariski closure:
    `AlgebraicGeometry.affineZariskiTopology`, `MvPolynomial.vanishingIdeal`,
    `MvPolynomial.zariskiClosure`, `MvPolynomial.zeroLocus`
    (`PaperLib.AlgebraicGeometry.Variety.AffineZariski`,
    `TauCeti.RingTheory.MvPolynomial.ZariskiClosure`).
  - Quasi-polynomials and minimal eventual periods:
    `EventuallyIsQuasiPolynomialOfPeriod`, `minEventualQuasiPeriod`
    (`PaperLib.Combinatorics.Enumerative.QuasiPolynomial`).
  - Dirichlet's theorem on primes in arithmetic progressions:
    `Nat.forall_exists_prime_gt_and_modEq` (`Mathlib.NumberTheory.LSeries.PrimesInAP`).

## Architecture & Module Map

- **Paper modules (all inside `namespace Papers.arxiv_2607_23076`)**:
  - `Papers/arxiv_2607_23076.lean`: umbrella export module.
  - `Papers/arxiv_2607_23076/QuotientSemigroup.lean`: `quotientBy`, two-generator membership and
    Sylvester's Frobenius formula, symmetry of `⟨a, b⟩` (`prop:symmetry`), Strazzanti's
    residue-minimum formula `numericalFrobenius_quotientBy_toNat_eq`, and the consecutive-generator
    gap reflection bijection.
  - `Papers/arxiv_2607_23076/Basic.lean`: parameter domains `𝒜`, `𝒟_all`, `𝒟_pp`, quotient
    Frobenius invariants `g(⟨a, b⟩ / p)`, `S_a`, `G(a, p)`, `w(a, p)`, and Section 2 elementary
    properties (`lem:membership2`, `lem:membership`, `prop:gaps-consecutive`,
    `prop:reflection-param`, `prop:quotient-residue`, `cor:modular-minimization`, `thm:Dirichlet`).
  - `Papers/arxiv_2607_23076/PolynomialDescriptions.lean`: `HasPolyRelation`,
    `HasFinitePolyDescription`, `HasFiniteRationalDescription`, `graphSet`, and Zariski density
    equivalence (`def:polynomial-description`, `def:zariski`, reductions for `cor:rational` and
    `cor:no-finite-rational`).
  - `Papers/arxiv_2607_23076/PolynomialSpecialization.lean`: `polyCoordEquiv`, `degLast`,
    `substLast`, `specCoord`, `card_roots_le_natDegree` (`lem:root-bound`),
    `finite_specCoord_four_eq_zero` (`lem:specialization`), `specialization_three_var`
    (`lem:specialization2`), `eq_zero_of_tendsto_slope_zero` (`lem:asymptotic-vanishing`), and
    hyperplane ideal division `mem_ideal_span_X_one_sub_X_zero_sub_one_iff`.
  - `Papers/arxiv_2607_23076/TwoGeneratorNonexistence.lean`: Section 3 explicit branch formula
    (`prop:explicit-branch`, `ex:branch`), Section 4.1 Dirichlet approximation
    (`lem:approximation`), and Section 4.2 four-variable polynomial nonexistence and corollaries
    (`thm:main`, `cor:finite-poly-intro`, `cor:zariski`, `cor:rational`).
  - `Papers/arxiv_2607_23076/ConsecutiveExactFormula.lean`: Section 5.1 stopping-index
    construction (`lem:stopping-index`, `def:IJ`), exact residue-class formula
    (`thm:exact-formula`, `thm:intro-exact`), quadratic quasi-polynomiality
    (`def:quasipolynomial`, `cor:quasipolynomial`), and the `p = 5` example (`ex:p=5`).
  - `Papers/arxiv_2607_23076/ConsecutiveNonexistence.lean`: Section 5.2 branch counts and
    fixed-`p` degree lower bounds (`lem:fiber-two`, `prop:branch-count`,
    `lem:distinct-polynomials`, `thm:fixed-p-degree`, `cor:unbounded-fixed-p`,
    `thm:fixed-p-prime-a`) and Section 6 global nonexistence, Zariski density, four-variable
    vanishing ideal/closure, and finite polynomial/rational nonexistence
    (`thm:global-all-a`, `cor:zariski-all-a`, `thm:global-prime-prime`,
    `cor:zariski-prime-prime`, `thm:intro-reduced`, `thm:four-variable-ideal`,
    `cor:no-finite-poly-reduced`, `cor:no-finite-rational`, `Corollary-II-PP`).

## Theorem-by-Theorem Correspondence

| Source label (`FNQuotientNoExist.tex`) | Lean declaration (`Papers.arxiv_2607_23076.*`) | Module |
|:--- |:--- |:--- |
| `thm:main` | `no_poly_relation_twoGen`, `not_hasPolyRelation_twoGen` | `TwoGeneratorNonexistence` |
| `cor:finite-poly-intro` | `not_hasFinitePolyDescription_twoGen`, `not_hasFinitePolyDescription_twoGen_all` | `TwoGeneratorNonexistence` |
| `thm:intro-exact` | `thm_intro_exact` | `ConsecutiveExactFormula` |
| `thm:intro-reduced` | `thm_intro_reduced` | `ConsecutiveNonexistence` |
| `Corollary-II-PP` | `cor_intro_reduced_pp` | `ConsecutiveNonexistence` |
| `lem:membership2` | `mem_closure_pair_iff_unique_residue` | `Basic` |
| `lem:membership` | `mem_consecutiveSemigroup_iff_div_mod`, `mem_consecutiveSemigroup_mul_add_iff` | `Basic` |
| `prop:gaps-consecutive` | `numericalGaps_consecutiveSemigroup` | `Basic` |
| `prop:reflection-param` | `bijective_consecutiveGapReflection` | `Basic` |
| `prop:symmetry` | `isSymmetricNumerical_closure_pair` | `QuotientSemigroup` |
| `prop:quotient-residue` | `numericalFrobenius_quotientBy_eq` | `Basic` |
| `cor:modular-minimization` | `consecutiveQuotFrob_eq_sub_div`, `consecutiveResidueMin_eq_sInf_triangle` | `Basic` |
| `def:polynomial-description` | `HasPolyRelation`, `HasFinitePolyDescription` | `PolynomialDescriptions` |
| `def:zariski` | `dense_affineZariski_graphSet_iff` | `PolynomialDescriptions` |
| `thm:Dirichlet` | `dirichlet_infinite_primes_modEq_int`, `dirichlet_infinite_primes_modEq` | `Basic` |
| `prop:explicit-branch` | `prop_explicit_branch` | `TwoGeneratorNonexistence` |
| `ex:branch` | `example_explicit_branch` | `TwoGeneratorNonexistence` |
| `lem:approximation` | `exists_approx_paramSetA_seq` | `TwoGeneratorNonexistence` |
| `lem:asymptotic-vanishing` | `eq_zero_of_tendsto_slope_zero` | `PolynomialSpecialization` |
| `lem:root-bound` | `card_roots_le_natDegree` | `PolynomialSpecialization` |
| `lem:specialization` | `finite_specCoord_four_eq_zero` | `PolynomialSpecialization` |
| `cor:zariski` | `dense_affineZariski_twoGenGraph` | `TwoGeneratorNonexistence` |
| `cor:rational` | `not_hasFiniteRationalDescription_twoGen` | `TwoGeneratorNonexistence` |
| `lem:stopping-index` | `stoppingSet_nonempty` | `ConsecutiveExactFormula` |
| `def:IJ` | `stopIndex`, `stopValue`, `stopIndex_bounds` | `ConsecutiveExactFormula` |
| `thm:exact-formula` | `consecutiveResidueMin_eq_stopIndex_mul_add`, `consecutiveQuotFrob_exact_formula` | `ConsecutiveExactFormula` |
| `def:quasipolynomial` | `IsQuasiPolynomialOn` | `ConsecutiveExactFormula` |
| `cor:quasipolynomial` | `cor_quasipolynomial` | `ConsecutiveExactFormula` |
| `ex:p=5` | `example_p_eq_five` | `ConsecutiveExactFormula` |
| `lem:fiber-two` | `card_fiber_stopIndex_stopValue_le_two`, `card_fiber_units_le_two` | `ConsecutiveNonexistence` |
| `prop:branch-count` | `card_branchSet_ge`, `card_branchSetUnits_ge` | `ConsecutiveNonexistence` |
| `lem:distinct-polynomials` | `branchPoly_injective`, `branchMvPoly_injective` | `ConsecutiveNonexistence` |
| `thm:fixed-p-degree` | `thm_fixed_p_degree` | `ConsecutiveNonexistence` |
| `cor:unbounded-fixed-p` | `cor_unbounded_fixed_p` | `ConsecutiveNonexistence` |
| `thm:fixed-p-prime-a` | `thm_fixed_p_prime_a` | `ConsecutiveNonexistence` |
| `lem:specialization2` | `specialization_three_var` | `PolynomialSpecialization` |
| `thm:global-all-a` | `no_poly_relation_consecutive_all`, `not_hasPolyRelation_consecutive_all` | `ConsecutiveNonexistence` |
| `cor:zariski-all-a` | `dense_affineZariski_consecutiveGraph_all` | `ConsecutiveNonexistence` |
| `thm:global-prime-prime` | `no_poly_relation_consecutive_pp`, `not_hasPolyRelation_consecutive_pp` | `ConsecutiveNonexistence` |
| `cor:zariski-prime-prime` | `dense_affineZariski_consecutiveGraph_pp` | `ConsecutiveNonexistence` |
| `thm:four-variable-ideal` | `vanishingIdeal_liftedGraphPP`, `zariskiClosure_liftedGraphPP` | `ConsecutiveNonexistence` |
| `cor:no-finite-poly-reduced` | `not_hasFinitePolyDescription_consecutive_pp`, `not_hasFinitePolyDescription_consecutive_all`, `not_hasFinitePolyDescription_consecutive_full` | `ConsecutiveNonexistence` |
| `cor:no-finite-rational` | `not_hasFiniteRationalDescription_consecutive_pp`, `not_hasFiniteRationalDescription_consecutive_full` | `ConsecutiveNonexistence` |

See `## Formalization Notes` for source verification notes.
