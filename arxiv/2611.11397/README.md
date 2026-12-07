# Formalization of *Inverse problem in difference Galois theory* (`arXiv:2611.11397v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ruyong Feng, *Inverse problem in difference Galois theory* (`arXiv:2611.11397v1`, primary source entry [`arXiv:2611.11397`](https://arxiv.org/abs/2611.11397)).

## Source & Attribution

- **Title**: *Inverse problem in difference Galois theory*
- **Author(s)**: Ruyong Feng
- **Copyright**: Copyright © 2026 Ruyong Feng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.11397 (`arXiv:2611.11397v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### `Papers/arxiv_2611_11397/` (`Papers.arxiv_2611_11397`)
- `Papers/arxiv_2611_11397/Defs.lean`: Difference field $(C(x), \sigma)$, finite poles/orders (`HasNoPoleAt`, `localRingAt`, `orderAt`, `poleSet`), coefficient group $T_A$ (`coeffGroupHopfIdeal`), first-jet vanishing at infinity (`inftySubring`, `IsOrderMinusTwo`, `HasZeroFirstJetAtInfty`), rational difference-invariant lines (`IsRationalDifferenceInvariantLine`), and rigidity hypothesis (`IsRigidityHypothesis`).
- `Papers/arxiv_2611_11397/Rigidity.lean`: Definition 2.1 (`coeffGroupHopfIdeal_eq_vanishingIdeal`), Lemma 2.2 (functorial control of singularities, first jet at infinity, and semisimplicity under algebraic representations), and Lemma 2.3 (local primitivity for arbitrary discrete valuation rings and $\mathcal{O}_s = C[x]_{(x-s)}$).
- `Papers/arxiv_2611_11397/RigidityThm.lean`: Theorem 2.5 (`rigidity`), non-semisimple $\mathrm{GL}_2$ counterexample (`example_glTwo_nonconstant_line`), and Remarks 2.6–2.7 (`remark_translation_invariant_iff`).
- `Papers/arxiv_2611_11397/Criterion.lean`: Theorem 2.8 (`no_proper_gauge_of_rigidity`, `criterion`).
- `Papers/arxiv_2611_11397/Realization.lean`: Lemma 3.1 (`unipotent_mem_identityComponent`, `exists_ga_bialgHom_of_isUnipotentPoint`).
- `Papers/arxiv_2611_11397/OneParamGeneration.lean`: Lemma 3.2 (`exists_finite_oneParam_generation`), $O(x^{-2})$ Lagrange interpolation curve (§3.2–3.3), and Lemma 3.3 (`notMem_span_rat_of_root_pow_sub_two`, `exists_dilation_notMem_span_rat`).
- `Papers/arxiv_2611_11397/MainTheorem.lean`: Lemma 3.4 (`exists_semisimple_generator_componentGroup`) and construction of rigid $A \in G(C(x))$ with $T_A = G$ (`exists_rigidity_coeffMatrix_of_isCyclic_componentGroup`).
- `Papers/arxiv_2611_11397/InverseProblem.lean`: Theorem 1.1 (`inverse_problem_of_isCyclic_componentGroup`).
- `Papers/arxiv_2611_11397/Examples.lean`: Section 4.1 ($\mathrm{SL}_2$ rigidity & $T_A = \mathrm{SL}_2$) and Section 4.2 ($\mathbb{G}_m$ rigidity & $T_A = \mathbb{G}_m$).
- `Papers/arxiv_2611_11397/ExamplesNormalizer.lean`: Section 4.3 (nonsplit normalizer $N_{\mathrm{SL}_2}(\mathbb{G}_m)$ rigidity & $T_A = G$).
- `Papers/arxiv_2611_11397/ExamplesCyclicPV.lean`: Section 4.4 (explicit quotient-algebra Picard–Vessiot ring for finite cyclic groups).
- `Papers/arxiv_2611_11397/ExamplesCriterion.lean`: Full Picard–Vessiot realizations for Sections 4.1–4.3 via `criterion` (`slTwoEx_isPV_and_gal_eq`, `glOneEx_isPV_and_gal_eq`, `normalizerEx_isPV_and_gal_eq`).
- `Papers/arxiv_2611_11397/Counterexamples.lean`: Sections 4.5–4.7 (counterexamples for arithmetic singularity/inverse-pole condition, semisimplicity, and first-order term at infinity, plus general two-coefficient resonance identity).
- `Papers/arxiv_2611_11397/ConstantGauge.lean`: Section 4.8 and Lemma 4.1 (`lemma_4_1_scalar_coboundary_resonance`, `constant_gauge_of_rigidity_to_semisimple`).
- `Papers/arxiv_2611_11397/HermiteChart.lean`: Section 5 Hermite interpolants, first-order local jets, rational-chart curve, and Zariski density (`hopfIdeal_eq_bot_of_regular_values_mem`).
- `Papers/arxiv_2611_11397/HermiteRealization.lean`: Section 5 alternative realization theorems (`exists_rigidity_coeffMatrix_via_hermiteChart_of_connected`, `inverse_problem_via_hermiteChart_of_semisimple_gen`).

### `PaperLib/` Supporting Modules
- `PaperLib/RingTheory/DifferenceRing/PicardVessiot.lean`: Difference Picard–Vessiot rings, difference Galois groups, and the gauge-criterion megatheorem `RingHom.exists_differencePicardVessiotRingFor_of_no_proper_gauge` (van der Put–Singer Prop. 1.21(3)).
- `PaperLib/RingTheory/DiscreteValuationRing/NonarchimedeanNorm/Basic.lean`: Canonical integer-valued additive valuation `IsDiscreteValuationRing.dvrAddValInt` on an arbitrary discrete valuation ring.
- `PaperLib/RepresentationTheory/AlgebraicGroup/SemisimpleTorusCover.lean`: Torus-covering theorem for semisimple points (Milne Cor. 17.36).
- `PaperLib/RepresentationTheory/AlgebraicGroup/RationalChart.lean`: Dense rational charts at the identity for connected linear algebraic groups, chart partial derivations, and Zariski-density criteria.

## Source Correspondence

| Source Reference | Lean Declaration(s) |
| :--- | :--- |
| Theorem 1.1 (`inverseproblemindifferenceGaloistheory.tex:84`) | `Papers.arxiv_2611_11397.inverse_problem_of_isCyclic_componentGroup`, `exists_rigidity_coeffMatrix_of_isCyclic_componentGroup` |
| Definition 2.1 (`inverseproblemindifferenceGaloistheory.tex:157`) | `poleSet`, `coeffGroupHopfIdeal`, `coeffGroupHopfIdeal_eq_vanishingIdeal` |
| Lemma 2.2 (`inverseproblemindifferenceGaloistheory.tex:166`) | `poleSet_repMatrix_subset`, `hasZeroFirstJetAtInfty_repMatrix`, `isSemisimple_repMatrix` |
| Lemma 2.3 (`inverseproblemindifferenceGaloistheory.tex:183`) | `vecAddVal`, `vecAddVal_smul`, `vecAddVal_mulVec_of_gl`, `IsDiscreteValuationRing.dvrAddValInt`, `dvr_vecAddVal_smul`, `dvr_vecAddVal_mulVec_of_gl`, `orderAtVec_smul`, `orderAtVec_mulVec_of_gl_localRingAt`, `exists_primitive_generator`, `primitive_generator_unique` |
| Definition 2.4 (`tex:234`) | `IsRationalDifferenceInvariantLine` |
| Theorem 2.5 (`rigidity`, `tex:246`) | `IsRigidityHypothesis`, `rigidity` |
| Example (`tex:295`) | `example_glTwo_nonconstant_line` |
| Remarks 2.6–2.7 (`tex:312,315`) | `remark_translation_invariant_iff` |
| Theorem 2.8 (`criterion`, `tex:332`) | `no_proper_gauge_of_rigidity`, `criterion` |
| Lemma 3.1 (`tex:371`) | `unipotent_mem_identityComponent`, `exists_ga_bialgHom_of_isUnipotentPoint` |
| Lemma 3.2 (`tex:391`) | `exists_finite_oneParam_generation` |
| §3.2–3.3 (`curve`, `Szero`, `tex:427,455`) | `o2Subalgebra`, `evalInftyO2`, `lagrangePoly`, `interpRat`, `interpSingPoly` |
| Lemma 3.3 (`tex:470`) | `notMem_span_rat_of_root_pow_sub_two`, `exists_dilation_notMem_span_rat` |
| Lemma 3.4 (`tex:481`) | `exists_semisimple_generator_componentGroup` |
| §4.1 $\mathrm{SL}_2$ (`tex:508`) | `isRigidityHypothesis_slTwoExA`, `coeffGroupHopfIdeal_slTwoExA`, `slTwoEx_isPV_and_gal_eq` |
| §4.2 $\mathbb{G}_m$ (`tex:525`) | `isRigidityHypothesis_glOneExA`, `coeffGroupHopfIdeal_glOneExA`, `glOneEx_isPV_and_gal_eq` |
| §4.3 Nonsplit normalizer (`tex:532`) | `normalizerSL2Torus_nonsplit`, `isRigidityHypothesis_normalizerExA`, `coeffGroupHopfIdeal_normalizerExA`, `normalizerEx_isPV_and_gal_eq` |
| §4.4 Finite cyclic group (`tex:548`) | `cyclicPV_isPV_and_gal_eq` |
| §4.5 Singularity/inverse counterexample (`tex:563`) | `counterex_isPV_and_trivial_gal`, `counterexA_one_mem_span_poleSet_and_pole_of_a`, `counterexA_coeffGroup_eq_bot`, `counterex_rho_degree_identity` |
| §4.6 Non-semisimple counterexample (`tex:577`) | `nonSemisimple_isPV_and_trivial_gal`, `nonSemisimpleA_coeffGroup_and_counterexample` |
| §4.7 First-order term counterexample (`tex:587`) | `firstOrder_counterexample`, `two_coeff_resonance_identity` |
| Lemma 4.1 & §4.8 (`tex:603`) | `lemma_4_1_scalar_coboundary_resonance`, `constant_gauge_of_rigidity_to_semisimple` |
| §5 Alternative Hermite chart (`tex:624`) | `hermiteBasisFunc_localJet_node`, `linearIndependent_hermiteChartTangent`, `hopfIdeal_eq_bot_of_regular_values_mem`, `exists_rigidity_coeffMatrix_via_hermiteChart_of_connected`, `inverse_problem_via_hermiteChart_of_semisimple_gen` |
