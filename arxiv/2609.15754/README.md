# Direct Generation of a Somos-4 Sequence from an Algebraic Generating Function (`arXiv:2609.15754`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: Thomas Scheuerle, *"Direct Generation of a Somos-4 Sequence from an Algebraic Generating Function"*, `arXiv:2609.15754` (submitted 2026-09-14), compiled file `direct_somos4_algebraic_gf.tex`.

None.

## Source & Attribution

- **Title**: *Direct Generation of a Somos-4 Sequence from an Algebraic Generating Function*
- **Author(s)**: Thomas Scheuerle
- **Copyright**: Copyright © 2026 Thomas Scheuerle (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15754 (`arXiv:2609.15754v1`, submitted 2026-09-14); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Thomas Scheuerle's preprint `direct_somos4_algebraic_gf.tex` (`arXiv:2609.15754`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using shared formal-power-series, Stieltjes continued-fraction, Hankel determinant, D-finiteness, discriminant, and hyperelliptic function-field genus results from `Mathlib`, `TauCeti`, and `PaperLib`.

Every algebraic identity, reconstruction theorem, quadratic generating-function equation, branch analysis, coefficient recurrence, Stanley D-finiteness deduction, generic `ℚ(λ, m, r, η, τ)` nondegeneracy theorem, and nonuniqueness construction compiled in `direct_somos4_algebraic_gf.tex` is formalized in full mathematical generality over commutative rings and fields (away from characteristic `2` where `2⁻¹` is used for square roots and the genus computation).

## Module Map

### Paper Modules (`Papers/arxiv_2609_15754/`)

- `Papers/arxiv_2609_15754.lean`: Top-level umbrella exporting all formalization modules for `arXiv:2609.15754`.
- [`SomosOrbit.lean`](Papers/arxiv_2609_15754/SomosOrbit.lean) (§2, §3, §3.1): `IsSomos4` (`A(1, τ)`), `somos4Seq`, two-step shifted companion `companionHankel`, `λ^n`-rescaling invariance `normalizedSomosSeq`, alternating `somosStieltjesCoeff` recurrence, `selectedStieltjesGF`, and bidirectional paired Hankel correspondence `selectedStieltjesGF_hankel_somos4`.
- [`TailClosure.lean`](Papers/arxiv_2609_15754/TailClosure.lean) (§3.2): Alternating tail recurrence `tailCoeff` / `IsTailRecurrence`, tail continued fraction `tailFraction`, quadratic closure Proposition (`tailFraction_quadratic`), two-step Möbius covariance (`two_tail_covariance`), branch uniqueness (`eq_tailFraction_of_quadratic`), and generic `ℚ(b, d, t)` nondegeneracy.
- [`AlgebraicGF.lean`](Papers/arxiv_2609_15754/AlgebraicGF.lean) (§3.2 end, §4, §4.1): Three-level Möbius recovery (`recover_full_fraction_levels`), explicit quadratic polynomials `somosPolyA`/`B`/`C` and generating-function identity `selectedStieltjesGF_quadratic`, discriminant factorization (`somosPoly_discriminant_factorization`), residual quartic `residualQuartic`, function-field genus `TauCeti.genus k (ResidualCurveField J τ) = 1` (`genus_residualCurveField`), and QRT map invariant conservation (`qrtInvariant_somosBeta`).
- [`BranchesAndRecurrence.lean`](Papers/arxiv_2609_15754/BranchesAndRecurrence.lean) (§5, §7): Double root at the origin, `m = 1` cancelled equation, desingularization `desingD`/`desingE`/`desingQuadEval` and `first_coeff_factorization`, explicit radical branches (`selectedStieltjesGF_eq_radical_branch`, `companion_radical_branch_quad`), rationalized branch identity, rational sign non-uniformity (`nonuniform_sign_posSqrt_rat`), convolution recurrence (`desing_coeff_recurrence`), unique branch characterization (`eq_selectedStieltjesGF_of_quadratic`), algebraicity, Stanley D-finiteness, and fixed-width P-recursiveness (`exists_pRecursive_selectedStieltjesGF`).
- [`CompanionAndNonuniqueness.lean`](Papers/arxiv_2609_15754/CompanionAndNonuniqueness.lean) (§6, §9): Coefficient-tail series `coeffTailSeries`, explicit `H_5` and `H_6`, two-step companion Hankel theorem `coeffTailSeries_hankel_eq_shift_two`, rational same-Hankel distinctness witness `(1, 1, 1, 1, 2)` vs `(1, 1, 3, 5, 2)`, Stieltjes pair-factor gauge nonuniqueness (`gaugeStieltjesCoeff`), paired-Hankel uniqueness (`eq_selectedStieltjesGF_of_paired_hankel`), positive binomial transform nonuniqueness (`posBinomTransform_selectedStieltjesGF_hankel`), exponential/scalar rescaling factors, and affine moment translations.
- [`GenericSpecialization.lean`](Papers/arxiv_2609_15754/GenericSpecialization.lean) (§8): Unconditional nondegeneracy over `ℚ(λ, m, r, η, τ)` (`generic_somosStieltjesCoeff_ne_zero`, `generic_genus_one_nonsingular`), assembled generic master theorem `generic_somos4_algebraic_gf_master`, and concrete rational specialization witnesses at `(1, 2, 1, 1, 1)` (`m ≠ 1`) and `(1, 1, 1, 1, 1)` (classic Somos-4, `m = 1`).
- `## Formalization Notes`: Notes on compiled source accuracy (`None.`).

### Supporting General Library Modules (`PaperLib/RingTheory/PowerSeries/`)

- `PaperLib/RingTheory/PowerSeries/StieltjesFraction.lean`: Formal unit and general Stieltjes continued fractions (`stieltjesUnit`, `stieltjesFraction`), tail-shift equations, polynomial continuants (`sFracNum`, `sFracDen`), determinant identity, and Padé-type order bounds.
- `PaperLib/RingTheory/PowerSeries/StieltjesHankel.lean`: Bounded-degree polynomial reversal `Polynomial.recipPoly`, shifted Hankel matrices/determinants/moment functionals, Gram–Hankel orthogonalization, and Heilermann–Wall--Flajolet--Krattenthaler ordinary and `1`-shifted Hankel product formulas.
- `PaperLib/RingTheory/PowerSeries/PairedHankel.lean`: Explicit `pairedStieltjesCoeff` reconstruction and formal-power-series uniqueness `eq_of_shiftedHankelDet_eq` from nonvanishing ordinary and `1`-shifted Hankel determinants.
- `PaperLib/RingTheory/PowerSeries/BinomialTransform.lean`: Positive binomial transform `posBinomTransform`, Euler generating-function identity `one_sub_X_mul_posBinomTransform`, Pascal matrix congruence preserving ordinary Hankel determinants, affine polynomial variable-shift invariance, and scalar/exponential rescaling laws.
