# Formalization of `arXiv:2605.10113v2`: Motzkin Paths with Two Variants of Level Steps on Odd Levels

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Recorded against the packaged v2 source `A176677-neu.tex` (`arXiv:2605.10113v2`, updated 2026-08-06). All formulas, theorem statements, holonomic recurrences, and power-series expansions across Sections 1, 2, and 3 of `A176677-neu.tex` match the Lean formalization verbatim:

- **Section 1 & Theorem 1**: `f₀(z) = (1 - 3z + 2z² - W) / (2(1 - z)z²)`, `f_{2k}(z) = (1 + s₁²) / ((1 - z) s₁^{2k+2})`, `g_{2k+1}(z) = 1 / (z s₁^{2k+2})`, and `F(1) + G(1) = 1 + 2z + 6z² + 19z³ + 62z⁴ + 205z⁵ + 684z⁶ + 2298z⁷ + 7764z⁸ + 26355z⁹ + ⋯`.
- **Section 2**: Quadratic algebraic equation, first-order and second-order ODEs, D-finiteness, and the four-term holonomic recurrence for OEIS A176677 (`1, 1, 2, 5, 14, 41, 123, 375, 1158, 3615`).
- **Section 3**: Switched weights `(2, 1)`, closed forms for `f₀`, `f_{2k}`, and `g_{2k+1}`, and coefficients `1, 2, 5, 13, 35, 97, 276, 804, 2391`.

`Holonomic.lean` also retains four sanity-check inequality/counting lemmas (`erratum_f0_printed_ne`, `erratum_evenLevel_printed_ne`, `erratum_openWalkSeries_card_one`, `erratum_openWalkSeries_card_two`) that rule out alternative sign/coefficient expressions from the earlier v1 preprint (`A176677.tex`, submitted 2026-08-05), all of which were corrected in `arXiv:2605.10113v2` (`A176677-neu.tex`).

## Source & Attribution

- **Title**: *Motzkin paths with two variants of level steps on odd levels -- a kernel method approach*
- **Author(s)**: Helmut Prodinger
- **Copyright**: Copyright © 2026 Helmut Prodinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10113 (`arXiv:2605.10113v2`, submitted 2026-08-05, updated 2026-08-06); arXiv math.CO (2026), `A176677-neu.tex`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate derivations, main theorems, holonomic recurrences, and switched-level formulas across Sections 1, 2, and 3 of `arXiv:2605.10113v2` are formalized and proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms, no unproved hypotheses, and no open-conjecture assumptions.

All declarations live inside `namespace Papers.arxiv_2605_10113` and are built directly on canonical upstream mathematical structures:
- `Combinatorics.MotzkinStep`, `Combinatorics.MotzkinPath`, and `Combinatorics.motzkinWeightSum` from `PaperLib.Combinatorics.LatticePath.Motzkin`;
- formal power series `R⟦X⟧`, derivatives `d⁄dX`, and formal Laurent series `K⸨X⸩` from `Mathlib`;
- power-series root extraction (`PowerSeries.exists_pow_eq_of_constantCoeff_eq_pow`) from `TauCeti.RingTheory.PowerSeries.Hensel`;
- D-finite power series (`PowerSeries.IsDFinite` and `PowerSeries.isDFinite_of_isAlgebraic`) from `TauCeti.RingTheory.PowerSeries.DFinite.Basic` and `PaperLib.RingTheory.PowerSeries.DFinite`.

All formulas, closed forms, holonomic recurrences, and initial series expansions across Sections 1, 2, and 3 of `A176677-neu.tex` (`arXiv:2605.10113v2`) match the formalization verbatim.

## Section-to-Module Mapping

| Source section (`A176677-neu.tex`) | Mathematical content | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Section 1 (Figs. 1–2) | Two-layer parity automaton, reachability invariants, bijection to parity-weighted Motzkin paths, step recurrences for `f_i`, `g_i`, cleared bivariate kernel system, open-path equation | [`Automaton.lean`](Papers/arxiv_2605_10113/Automaton.lean) | `ParityLayer`, `TwoLayerWalk`, `ParityMotzkinPath`, `OddVariantMotzkinPath`, `EvenVariantMotzkinPath`, `card_parityMotzkinPath_eq_motzkinWeightSum`, `twoLayerWalkEvenEquiv`, `twoLayerWalkOddEquiv`, `topWalkSeries_zero_eq`, `topWalkSeries_succ_eq`, `botWalkSeries_zero_eq`, `botWalkSeries_succ_eq`, `bivarSystem_top`, `bivarSystem_bot`, `bivarDenom_mul_bivarTopSeries`, `bivarDenom_mul_bivarBotSeries`, `openWalkSeries_functional_eq`, `evalSeries` |
| Section 1 (Theorem 1) | Discriminant radical `W`, four kernel roots `s₁..s₄`, quartic factorization, cancellation of bad roots `s₃, s₄`, closed forms for `f₀`, `f_{2k}`, `g_{2k+1}`, and open paths `F(1) + G(1)` | [`KernelMethod.lean`](Papers/arxiv_2605_10113/KernelMethod.lean) | `kernelDiscriminant`, `kernelRadical`, `kernelSmallRoot`, `kernelRoot₁`..`kernelRoot₄`, `kernelDenom_factorization_poly`, `kernelDenom_factorization_series`, `evalSeries_kernelSmallRoot_bivarDenom`, `one_sub_mul_topWalkSeries_zero`, `topWalkSeries_one_two_zero_laurent`, `bivarBotLaurent_eq`, `bivarTopLaurent_one_two_eq`, `botWalkSeries_odd_laurent`, `topWalkSeries_one_two_even_laurent`, `openWalkSeries_one_two_laurent_eq_radical`, `openWalkSeries_one_two_laurent_eq_s1`, `main_theorem_oddVariant` |
| Section 2 & sanity-check inequalities | Algebraic equation, 1st-order inhomogeneous and 2nd-order homogeneous ODEs, D-finiteness of `f₀` and `F(1) + G(1)`, 4-term holonomic recurrence with uniqueness, exact OEIS A176677 (`m(0)..m(9)`) and open-path (`o(0)..o(9)`) coefficients, Section 1 sanity-check inequalities | [`Holonomic.lean`](Papers/arxiv_2605_10113/Holonomic.lean) | `topWalkSeries_one_two_algebraic_eq`, `topWalkSeries_one_two_ode_first`, `topWalkSeries_one_two_ode_hom`, `topWalkSeries_one_two_isDFinite`, `topWalkSeries_one_two_recurrence`, `topWalkSeries_one_two_init`, `topWalkSeries_one_two_unique_of_recurrence`, `topWalkSeries_one_two_coeffs`, `openWalkSeries_one_two_algebraic_eq`, `openWalkSeries_one_two_isDFinite`, `openWalkSeries_one_two_recurrence`, `openWalkSeries_one_two_coeffs`, `erratum_f0_printed_ne`, `erratum_evenLevel_printed_ne`, `erratum_openWalkSeries_card_one`, `erratum_openWalkSeries_card_two` |
| Section 3 (Fig. 3) | Switched even/odd level weights `(2, 1)`, closed forms for `f₀`, `f_{2k}`, `g_{2k+1}`, plus algebraic equation, ODEs, D-finiteness, holonomic recurrence, and coefficients `1..2391` | [`SwitchedLevels.lean`](Papers/arxiv_2605_10113/SwitchedLevels.lean) | `two_mul_one_sub_two_mul_X_mul_X_sq_mul_topWalkSeries_two_one`, `topWalkSeries_two_one_zero_laurent`, `bivarTopLaurent_two_one_mul_good_factors`, `bivarTopLaurent_two_one_eq`, `topWalkSeries_two_one_even_laurent`, `botWalkSeries_two_one_odd_laurent`, `main_theorem_evenVariant`, `topWalkSeries_two_one_algebraic_eq`, `topWalkSeries_two_one_ode_first`, `topWalkSeries_two_one_ode_hom`, `topWalkSeries_two_one_isDFinite`, `topWalkSeries_two_one_recurrence`, `topWalkSeries_two_one_init`, `topWalkSeries_two_one_coeffs` |
