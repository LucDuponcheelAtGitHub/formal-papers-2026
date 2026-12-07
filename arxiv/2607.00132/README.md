# Formalization of *On a moment determinacy conjecture of Bertoin and Yor*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None.

## Source & Attribution

- **Title**: *On a moment determinacy conjecture of Bertoin and Yor*
- **Author(s)**: Martin Minchev
- **Copyright**: Copyright © 2026 Martin Minchev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.00132v1 (`arXiv:2607.00132v1`); DOI: https://doi.org/10.1214/26-ecp829; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate propositions, and main theorems of `main.tex` are formalized completely inside `namespace Papers.arxiv_2607_00132` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

Both directions of the main characterization (`thm:main`) hold on the real line (Hamburger moment problem) as well as on the positive half-line `(0, ∞)` (Stieltjes moment problem): when the Lévy measure `Π` assigns positive mass to `(0, ∞)`, `exists_ne_same_moments_Ioi_of_levyMeasure_Ioi_pos` constructs a distinct probability measure supported on `(0, ∞)` sharing all moments with `1 / I_ξ`; when `Π((0, ∞)) = 0`, `isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero` proves uniqueness across all Borel probability measures on `ℝ`.

## Module & Declaration Map

| Paper Reference | Description | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| `eq:standing` | Standing assumptions (`ψ(q) < ∞` for `q ≥ 0`, `0 < ψ'(0+) = E(ξ₁) < ∞`), `I_ξ`, `X_ξ = 1 / I_ξ`, laws, Lévy measure `Π` | `IsStandingLevy`, `laplaceExponent`, `recipExpFunctional`, `lawExpFunctional`, `lawRecipExpFunctional`, `levyMeasureOf`, `ae_integrableOn_exp_neg_Ioi_of_standing` | `Papers/arxiv-2607.00132/Defs.lean` |
| `prop:subkrein`, `eq:krein` | Krein indeterminacy criterion for subdensities on `(0, ∞)` | `exists_ne_same_moments_of_subdensity_lintegral`, `not_isMomentDeterminate_of_subdensity_lintegral`, `not_isMomentDeterminate_of_subdensity` | `Papers/arxiv-2607.00132/SubKrein.lean` |
| `eq:BY`, `thm:main` (←) | Bertoin–Yor negative-moment identity and reverse direction (`Π((0, ∞)) = 0 → IsMomentDeterminate (1 / I_ξ)`) | `bertoinYor_moment_eq`, `bertoinYor_moment_eq_derivWithin`, `integral_pow_lawRecipExpFunctional_eq_bertoinYor`, `exists_laplaceExponent_le_mul_sq_of_levyMeasure_Ioi_eq_zero`, `exists_integral_pow_recipExpFunctional_le_mul_factorial`, `exists_pos_integrable_exp_mul_recipExpFunctional`, `isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_eq_zero` | `Papers/arxiv-2607.00132/BertoinYorMoments.lean` |
| `fig:group`, `eq:scale`, `eq:lipschitz`, `eq:preimage` | Scale intervals `ℐ_m`, deterministic frozen-jump map `F_m`, monotonicity, Lipschitz bound, endpoint crossings, and preimage Lebesgue lower bound | `scaleLevel`, `scaleInterval`, `frozenJumpPart`, `frozenExpFunc`, `frozenExpFunc_mono`, `frozenExpFunc_lipschitz`, `frozenExpFunc_left_lt`, `frozenExpFunc_right_gt`, `volume_preimage_frozenExpFunc_ge` | `Papers/arxiv-2607.00132/GroupOfJumpsMap.lean` |
| `eq:control-eta`, `eq:q-m` | Small-jump supremum control and single-scale selected-jump Fubini coupling | `exists_smallJump_bdd_pos`, `scaleSubdensity_single_scale` | `Papers/arxiv-2607.00132/GroupOfJumpsCoupling.lean` |
| `prop:group`, `eq:hI-lower` | Subdensity lower bound `h_I(y) ≥ c₁ exp (-c₂ (log (1 / y))²)` near `0` when `Π((0, ∞)) > 0` | `exists_subdensity_expFunctional_lower_bound` | `Papers/arxiv-2607.00132/GroupOfJumps.lean` |
| `thm:main` (→, ↔) | Forward direction (`Π((0, ∞)) > 0`) and complete moment-determinacy equivalence | `exists_ne_same_moments_Ioi_of_levyMeasure_Ioi_pos`, `not_isMomentDeterminate_lawRecipExpFunctional_of_levyMeasure_Ioi_pos`, `isMomentDeterminate_lawRecipExpFunctional_iff` | `Papers/arxiv-2607.00132/MainTheorem.lean` |
| Non-vacuity witnesses | Explicit joint witnesses in both regimes (linear drift `t * c` and unit-rate compound Poisson with jump size `2`) | `isStandingLevy_linearDrift`, `isMomentDeterminate_linearDrift_witness`, `not_isMomentDeterminate_compoundPoisson_dirac_two_witness` | `Defs.lean`, `BertoinYorMoments.lean`, `MainTheorem.lean` |
