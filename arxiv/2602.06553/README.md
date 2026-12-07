# Formalization of `arXiv:2602.06553v1` (`arxiv-2602.06553`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gergely Bérczi, *Evolving Ranking Functions for Canonical Blow-Ups in Positive Characteristic* (`arXiv:2602.06553v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

1. **Introductory nodal cubic sign (`Berczi_Resolutions.tex`, Section 1, lines 64–73, `arXiv:2602.06553v1`)**:
   The text writes the introductory plane curve over $\mathbb{R}^2$ (more generally $k^2$) as
   $$y^2 - x^3 + x^2 = 0$$
   and states that substituting $y = xt$ gives
   $$x^2(t^2 - x - 1) = 0,$$
   so that the proper transform $t^2 - x - 1 = 0$ is nonsingular and meets the exceptional divisor $x = 0$ (at two real points $t = \pm 1$ for a nodal singularity). Under $y = xt$, however, the printed polynomial $y^2 - x^3 + x^2$ evaluates to $x^2(t^2 - x + 1)$, whose real locus has an isolated point at the origin and no real intersection points with $x = 0$; the stated blow-up equation $x^2(t^2 - x - 1) = 0$ corresponds instead to the standard nodal cubic $y^2 - x^3 - x^2 = 0$.
   - **Lean counterexample**: `Papers.arxiv_2602_06553.printedIntroCubic_blowup_ne_claimed_real` (together with `planeBlowupXChart_printedIntroCubic`) in [`Background.lean`](Papers/arxiv_2602_06553/Background.lean) proves `planeBlowupXChart ℝ (printedIntroCubic ℝ) ≠ X 0 ^ 2 * (X 1 ^ 2 - X 0 - 1)` in `MvPolynomial (Fin 2) ℝ`.
   - **Amended formalization**: `Papers.arxiv_2602_06553.nodalCubic` defines $y^2 - x^3 - x^2$, and `nodalCubic_singular_at_origin`, `planeBlowupXChart_nodalCubic`, and `nodalProperTransform_gradient_ne_zero` prove singularity at $(0, 0)$, the blow-up factorization $x^2(t^2 - x - 1)$, and non-vanishing gradient of the proper transform over any field.

## Source & Attribution

- **Title**: *Evolving Ranking Functions for Canonical Blow-Ups in Positive Characteristic*
- **Author(s)**: Gergely Bérczi
- **Copyright**: Copyright © 2026 Gergely Bérczi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.06553 (`arXiv:2602.06553v1`); arXiv math.AG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Open conjectures**: Conjecture 1 (`CleanLexWeierstrassConjecture`, Section 7.1) and Conjecture 2 (`DiscretizedRankingConjecture` and `R100HeavyTailConjecture`, Section 7.3) are open mathematical conjectures and are formalized faithfully as named `Prop` predicates with intended-domain non-vacuity verified over `ZMod 3`. `DiscretizedRankingConjecture` and `R100HeavyTailConjecture` evaluate discretized `Lex (Fin 5 → ℕ)` rankers under the Section 5 harness parameters (`K = 30`, `m = 5`), whereas `CleanLexWeierstrassConjecture` into `Lex (Fin 5 → ℝ)` uses unbounded `IsBoundedDelayBefore` with existential window `m ≥ 1`.
- **Experimental benchmarks**: All mathematical definitions, lemmas, counterexample proofs, and repair theorems in Sections 1–7 and Appendix B are formalized in full; the empirical AlphaEvolve run logs and score tables across the 24 broad, 71 focused, and 100 extended singularities in Appendices A.1–A.4 are computational experiments motivating the theorems and conjectures, rather than universal mathematical claims beyond the explicitly verified cases.
- **Note**: A sign discrepancy in the introductory nodal cubic example of Section 1 is documented with a Lean counterexample and amended version in `## Formalization Notes`.

## Section-to-Module Map

| Paper section / item | Lean module | Key declarations |
|:--- |:--- |:--- |
| Root export | [`Papers.arxiv_2602_06553`](Papers/arxiv_2602_06553/) | Re-exports all five paper modules |
| Sec. 1 Nodal cubic blow-up | [`Background.lean`](Papers/arxiv_2602_06553/Background.lean) | `nodalCubic`, `printedIntroCubic`, `planeBlowupXChart_nodalCubic`, `printedIntroCubic_blowup_ne_claimed_real` |
| Sec. 2.1–2.2 Order, coeff. ideals & Hauser kangaroo (char 2) | [`Background.lean`](Papers/arxiv_2602_06553/Background.lean) | `originPrime`, `natCast_le_orderAt_originPrime_iff`, `coeffIdealV0`, `boundaryMonomialIdeal`, `hauser_kangaroo_shade_jump`, `atwInvariant`, `toroidal_monomial_chart_order_drop` |
| Sec. 2.2 Def. 1 Bounded-delay descent & termination | [`Background.lean`](Papers/arxiv_2602_06553/Background.lean) | `runningBest`, `IsBoundedDelayDescent`, `IsBoundedDelayBefore`, `runningBest_add_lt_iff_exists_strict_step`, `exists_terminal_of_isBoundedDelayBefore`, `exists_terminal_of_lex_nat_boundedDelay` |
| Sec. 3 Canonical blow-up simulator | [`Simulator.lean`](Papers/arxiv_2602_06553/Simulator.lean) | `TaggedHypersurface`, `boundaryIdeal`, `IsPolynomialPresentation`, `ordProxy`, `ordZ`, `excExponent`, `initialExponentSet_nonempty`, `selectCenter`, `updateBoundary`, `rewriteMonomials`, `simulatorStep`, `simulatorTrajectory`, `IsMonomialPhase` |
| Sec. 4 All 26 singularity features ($f_0$–$f_{25}$) & char-$p$ Jacobian bridges | [`Features.lean`](Papers/arxiv_2602_06553/Features.lean) | `feat0MaxOrder` .. `feat25BoundaryMultSum`, `baseInitialIdeal`, `feat21HilbertSamuelBase_eq_choose_sub_card`, `featureVec`, `pderiv_monomial_one_ne_zero_iff`, `feat6JacVanish_eq_one_iff_pderiv_zero` |
| Sec. 5 Evaluation harness & Sec. 7.2 discretization $\Pi$ | [`Features.lean`](Papers/arxiv_2602_06553/Features.lean) | `IsMonomialNormalized`, `stoppingIndex`, `IsHarnessBoundedDelay`, `isHarnessBoundedDelay_iff_window`, `IsOrderAligned`, `IsWeightedOrderAligned`, `discretize`, `discretizeInt` |
| Sec. 7.1 & App. B.1 $\mathcal{R}$, $\mathcal{R}_{\mathrm{lex}}$, Lemma 1 & Conjecture 1 | [`Counterexamples.lean`](Papers/arxiv_2602_06553/Counterexamples.lean) | `atan2Real`, `rCombined`, `rLex`, `clean_lex_counterexample_violates_m5`, `clean_lex_counterexample_violates_m10`, `clean_lex_counterexample_violates_all_windows`, `clean_lex_counterexample_poly_violates`, `IsMonicWeierstrassFamilyPoly`, `CleanLexWeierstrassConjecture` |
| Sec. 7.2 & App. B.2 $\mathcal{R}_{\mathrm{disc}}$ & Lemma 2 | [`Counterexamples.lean`](Papers/arxiv_2602_06553/Counterexamples.lean) | `rDisc`, `rDiscInt`, `floor_hundred_mul_log_ten`, `discCounterexample_ranks_0_to_4`, `discCounterexample_rank_9`, `disc_counterexample_violates_m5`, `disc_counterexample_poly_violates_m5` |
| Sec. 7.3 & App. B.3 Saturated score, $\mathcal{R}_{100}$, repair theorem & Conjecture 2 | [`RobustRanker.lean`](Papers/arxiv_2602_06553/RobustRanker.lean) | `saturatedScore`, `saturatedScore_solve_dominates_penalty_reduction`, `r100Raw`, `r100`, `r100_repairs_disc_counterexample_m5`, `IsMonicPurelyInseparableDim4P3Poly`, `DiscretizedRankingConjecture`, `IsHeavyTailMixedExtension`, `R100HeavyTailConjecture`, `conjecture2_discCounterexample_nonvacuous_zmod3`, `r100HeavyTailConjecture_premises_nonvacuous_zmod3` |
