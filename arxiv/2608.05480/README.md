# Formalization of `arXiv:2608.05480`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Modularity of Point Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities** by Kenny Lau and Ken Ono.

## Source & Attribution

- **Title**: *Modularity of Point Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities*
- **Author(s)**: Kenny Lau, Ken Ono
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2608.05480 (`arXiv:2608.05480`, initial submission `arXiv:2608.05480v1`, Publication Date 2026-08-06, `main.tex`, as recorded in `SOURCE_LICENSE.txt`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2608.05480.lean`, `Papers/arxiv-2608.05480/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Completeness

This formalization covers all mathematical definitions, constructions, lemmas, propositions, theorems, corollaries, examples, remarks, and figure combinatorics in `main.tex`:

1. **Unconditional results (`thm_main_part2`, `thm_main_part3`, `cor_tableau_model*`, `rem_strata*`, `thm_fixed_boundary*`, `thm_master*`)**:
   - **Theorem 1.1(2)–(3)** (`thm_main_part2`, `thm_main_part2_expanded`, `huangJiangOblomkovConjectureAt_three`, `thm_main_part3`, `thm_main`): unconditional proof of the $a = 3$ layer $Z_{3,b}(q) = P_{3,b}(q)$ of the Huang–Jiang–Oblomkov conjecture for every integer $b > 3$ coprime to $3$ and all $\lVert q \rVert < 1$, identification of $Z_{3,b}(q)$ with finite products of level-$(b+3)$ Jacobi theta quotients, holomorphicity and nonvanishing on $\mathbb{H}$, weight-$0$ modularity with character of order dividing $12(b+3)$ on $\Gamma(b+3)$, and rational-$q$-power asymptotics at every cusp $\sigma \in \mathrm{SL}(2, \mathbb{Z})$.
   - **Warnaar $A_2$ matching & fixed-boundary theory**: Remark 1.2 (`rem_fermionic*`), Theorem 3.1 (`thm_fixed_boundary*`), Lemma 3.2 (`semigroupQuadForm_three_mul_{sub,add}_one`), Theorem 3.3 (`thm_master*`), Remark 3.4 (`rem_laurent`), Lemma 3.5 (`internal_inv_add_statJ*`), Proposition 3.6 (`prop_left_supernomial*`), Remark 3.7 (`rem_normalizer_laurent`), and Lemma 3.8 (`semigroupThetaSeries_three_mul_{sub,add}_one_eq_reassemble*`), together with supporting Macdonald $A_2^{(1)}$ / Warnaar $A_2$ Andrews–Gordon proofs in `PaperLib.NumberTheory.QSeries.MacdonaldA2` and `PaperLib.NumberTheory.QSeries.WarnaarAndrewsGordon`.
   - **Tableau model, stratum decomposition & examples**: Corollary 1.4 (`cor_tableau_model*`, valid for all $\lVert q \rVert < 1$ including $q = 0$), Remark 1.5 (`rem_strata*`, `rem_strata_negative_exponent_witness`), Example $(3, 4)$ (`ex:34-gaps`, `fig:gap34`), Example $(2, 3)$, Example $(3, 10)$ (`example_three_ten*`), Figure 2 (`figTwoSSYT_spec`), and Figure 3 (`example_fig_multitableau_pair`, `fig_multitableau_left_panel`).
2. **Bibliographic remark**: The Section 1 remark *"AxiomProver Certificate"* (`main.tex:405–411`) is an external repository pointer rather than a mathematical statement.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `AddSubmonoid.HuangJiangOblomkovPointCountHypothesis` and `AddSubmonoid.HuangJiangOblomkovPointCountHypothesisFor` (`PaperLib.NumberTheory.NumericalSemigroup.CurvePointCount`) — algebraic-geometric finite-field orbital point-count identity $P_{a,b}^{\mathrm{pt}}(|F|^{-1}) = Z_{a,b}(|F|^{-1})$ cited in Section 1 (the HJO point-count and normalized $P_{a,b}^{\mathrm{pt}}$ identities) from Huang, Jiang, and Oblomkov, *The Quot scheme of points on torus knot singularities* (HJO, unpublished manuscript in preparation). Used as explicit hypotheses in `Papers.«arxiv-2608.05480».thm_main_part1_for`, `Papers.«arxiv-2608.05480».thm_main_part1`, `Papers.«arxiv-2608.05480».thm_main_for`, and the first conjunct of `Papers.«arxiv-2608.05480».thm_main`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| §1 (Example `(3, 4)`, Figure 1), §2, §3.1 (Lemma 3.2, $B_{\boldsymbol r,s}$ weight and domain) | [`SemigroupQuadratic.lean`](Papers/arxiv_2608_05480/SemigroupQuadratic.lean) | `frobenius_three_four`, `pairGapFinset_three_four`, `pairRectToGap_three_four`, `semigroupOrder_three_four`, `semigroupThetaSeries_two_three`, `intQBinom`, `qBinom_inv_unit`, `semigroupQuadForm_three_mul_sub_one`, `semigroupQuadForm_three_mul_add_one`, `AdmissibleAZ`, `fermionicWeightB` |
| §3.6 (Lemma 3.8, series reassembly), §1 Example `(3, 10)` | [`SeriesReassembly.lean`](Papers/arxiv_2608_05480/SeriesReassembly.lean) | `fixedBoundarySeriesPlus`, `fixedBoundarySeriesMinus`, `summable_norm_reassemble_plus`, `semigroupThetaSeries_three_mul_sub_one_eq_reassemble`, `semigroupThetaSeries_three_mul_add_one_eq_reassemble`, `frobenius_three_ten`, `pairGapFinset_three_ten`, `semigroupQuadForm_three_ten`, `mem_semigroupIntCone_three_ten_iff`, `semigroupThetaSeries_three_ten_eq_explicit` |
| §2.2 (Proposition 2.4), §1 (charge $r_{a,b}$ and product $P_{a,b}$), §3.6 (Theorem 1.1 part 3) | [`ChargeModularity.lean`](Papers/arxiv_2608_05480/ChargeModularity.lean) | `warnaar_a2_minus`, `warnaar_a2_plus`, `semigroupCharge_three_eq`, `thetaShifts3`, `semigroupChargeProduct_three_eq_thetaQuotient`, `semigroupChargeProduct_three_ten`, `modularChargeFunction3`, `modularChargeCharacter3`, `modularChargeFunction3_smul`, `exists_rat_cusp_asymptotics_modularChargeFunction3` |
| §2.1 (Figure 2, Proposition 2.1, Remark 2.2, Proposition 2.3), §3.3 boundary $\mu$ | [`SupernomialBoundary.lean`](Papers/arxiv_2608_05480/SupernomialBoundary.lean) | `figTwoDiagram`, `figTwoSSYT`, `figTwoSSYT_spec`, `prop_tableau_supernomial`, `rem_order_vs_content`, `prop_schilling_A1_poly`, `prop_schilling_A1`, `boundarySize`, `boundaryPartition`, `rowWeight_boundaryPartition`, `twoBlockLengthsMinus`, `twoBlockLengthsPlus`, `admissibleAZ_and_sum_levelCounts` |
| §3.3 (fiber generating function, Lemma 3.5, Figure 3) | [`MultitableauFiber.lean`](Papers/arxiv_2608_05480/MultitableauFiber.lean) | `statJa`, `statJz`, `sum_pow_statJa_add_statJz_eq_fermionicWeightB`, `internal_inv_add_statJa`, `internal_inv_add_statJz`, `example_fig_multitableau_pair`, `fig_multitableau_left_panel` |
| §3.3 (Proposition 3.6, Remark 3.7) | [`MultitableauExpansion.lean`](Papers/arxiv_2608_05480/MultitableauExpansion.lean) | `crossInv_minus`, `crossInv_plus`, `prop_left_supernomial_unit`, `prop_left_coinv_unit`, `prop_left_supernomial_laurent`, `prop_left_supernomial_field`, `rem_normalizer_laurent` |
| §3.2 & §3.4 (Theorem 3.3, Remark 3.4), §3 & §3.5 (Theorem 3.1) | [`MasterTransformation.lean`](Papers/arxiv_2608_05480/MasterTransformation.lean) | `thm_master_fixedM_unit`, `thm_master_unit`, `thm_master_laurent`, `thm_master_field`, `rem_laurent`, `thm_fixed_boundary_plus_poly`, `thm_fixed_boundary_minus_poly`, `thm_fixed_boundary_plus`, `thm_fixed_boundary_minus`, `thm_fixed_boundary_plus_tsum`, `thm_fixed_boundary_minus_tsum` |
| §1 (Remark 1.2, Theorem 1.1 (1)–(3), HJO $a=3$, Example `(3, 10)`) | [`PointCountIdentities.lean`](Papers/arxiv_2608_05480/PointCountIdentities.lean) | `rem_fermionic_minus`, `rem_fermionic_plus`, `rem_fermionic`, `thm_main_part1_for`, `thm_main_part1`, `thm_main_part2`, `thm_main_part2_expanded`, `huangJiangOblomkovConjectureAt_three`, `thm_main_part3`, `thm_main_for`, `thm_main`, `example_three_ten_identity`, `example_three_ten_full` |
| §1 (Remark 1.5) | [`SupernomialStrata.lean`](Papers/arxiv_2608_05480/SupernomialStrata.lean) | `rem_strata_plus`, `rem_strata_plus_tsum`, `rem_strata_minus`, `rem_strata_minus_tsum`, `rem_strata_negative_exponent_witness` |
| §1 (Corollary 1.4), joint non-vacuity | [`TableauModel.lean`](Papers/arxiv_2608_05480/TableauModel.lean) | `cor_tableau_model_fixed_plus`, `cor_tableau_model_fixed_minus`, `cor_tableau_model_plus`, `cor_tableau_model_minus`, `cor_tableau_model_oneRowMultitableau_plus`, `cor_tableau_model_oneRowMultitableau_minus`, `cor_tableau_model`, `witness_thm_main_nonvacuous` |
| Paper-independent foundations | `PaperLib.*` leaves | `PaperLib.RingTheory.HabiroRing.QAnalogue`, `PaperLib.NumberTheory.QSeries.MacdonaldA2`, `PaperLib.NumberTheory.QSeries.WarnaarAndrewsGordon`, `PaperLib.NumberTheory.NumericalSemigroup.SemigroupThetaSeries`, `PaperLib.NumberTheory.NumericalSemigroup.CurvePointCount`, `PaperLib.NumberTheory.ModularForms.LevelThetaQuotient`, `PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.Supernomial`, `PaperLib.Combinatorics.SymmetricFunction.HallLittlewood.FermionicSupernomial` |

## Verification

- Build: `lake build`
- Linter: `lake exe runLinter --no-build`
- Module system: scoped `lake exe module-system 'Papers.«arxiv-2608.05480»'` and touched `PaperLib` leaves
- Axiom audit: `lake exe axioms --module 'Papers.«arxiv-2608.05480»'`

## Related formalizations

- **AxiomMath/RR_a3 (Lean 4 formalization by Kenny Lau, Ken Ono, and AxiomProver)** ([https://github.com/AxiomMath/RR_a3](https://github.com/AxiomMath/RR_a3)) — Authors' original AxiomProver Lean 4 formalization accompanying arXiv:2608.05480 (2026); this Lean 4 package is an independent AI-generated formalization from the paper.
