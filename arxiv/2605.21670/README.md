# Boundedness of the Hardy–Littlewood Maximal Operator on Generalized Fofana Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces* (`arXiv:2605.21670v1`) by Pokou Nagacy, Berenger Akon Kpata, and Nouffou Diarra.

## Source & Attribution

- **Title**: *Boundedness of the Hardy-Littlewood maximal operator on generalized fofana spaces*
- **Author(s)**: Pokou Nagacy, Berenger Akon Kpata, Nouffou Diarra
- **Copyright**: Copyright © 2026 Pokou Nagacy, Berenger Akon Kpata, Nouffou Diarra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.21670 (`arXiv:2605.21670v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, propositions, lemmas, remarks, and theorems in Sections 1–3 of `Nagacy-Kpata-Diarra_manuscript-generalized-Fofana-spaces.tex` (`arXiv:2605.21670v1`) are formalized in Lean 4 on canonical `Mathlib` and `TauCeti` carriers (`EuclideanSpace ℝ (Fin d)`, `MeasureTheory.volume`, `MeasureTheory.eLpNorm`, `MeasureTheory.AEEqFun`, and `TauCeti.maximalFunction`), isolated in `namespace Papers.arxiv_2605_21670` and proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure & Source Correspondence

| Module | Source Reference (`arXiv:2605.21670v1`) | Main Lean Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_21670/Amalgam.lean`](Papers/arxiv_2605_21670/Amalgam.lean) | Section 1 cubes & amalgam norms; Proposition 2.1(1)–(4) | `amalgamCube`, `eContAmalgamNorm`, `eDiscAmalgamNorm`, `eContAmalgamNorm_equiv_eDiscAmalgamNorm`, `DiscAmalgamSpace`, `ContAmalgamSpace`, `discAmalgamSpace_eq_contAmalgamSpace`, `eContAmalgamNorm_mono_exponent_left`, `eContAmalgamNorm_mono_exponent_right` |
| [`Papers/arxiv_2605_21670/WeightClass.lean`](Papers/arxiv_2605_21670/WeightClass.lean) | Definition 2.2; Remark 2.3; Tail condition (3.1); Lemma 3.3 | `IsFofanaWeight`, `fofanaWeightSet`, `IsFofanaWeight.exists_doubling`, `fofanaWeightSet_anti_left`, `fofanaWeightSet_mono_right`, `fofanaTailIntegrand`, `IsFofanaWeight.exists_dyadic_rpow_mul_le_setLIntegral`, `powerFofanaWeight`, `logFofanaWeight` |
| [`Papers/arxiv_2605_21670/FofanaSpace.lean`](Papers/arxiv_2605_21670/FofanaSpace.lean) | Definition 2.4; Remark 2.5(1)–(5); Propositions 2.6, 2.7, 2.8 | `fofanaScaleWeight`, `eContFofanaNorm`, `eDiscFofanaNorm`, `eContFofanaNorm_equiv_eDiscFofanaNorm`, `eContFofanaNorm_powerFofanaWeight_eq`, `eContFofanaNorm_exponent_top_eq`, `GenFofanaSpace`, `GenFofanaSpace.instCompleteSpace`, `genFofanaSpace_mono_left`, `genFofanaSpace_mono_right`, `eContFofanaNorm_indicator_ball_equiv` |
| [`Papers/arxiv_2605_21670/MaximalBoundedness.lean`](Papers/arxiv_2605_21670/MaximalBoundedness.lean) | Section 3; Equation (3.2); Theorem 3.1; Remark 3.2 | `maximalFunction_indicator_ball_le_dyadic`, `eLpNorm_maximalFunction_restrict_ball_rpow_le`, `eContAmalgamNorm_rpow_maximalFunction_le_dyadic`, `eContFofanaNorm_maximalFunction_le`, `genFofanaSpace_maximalFunction_mem_and_le`, `eContFofanaNorm_maximalFunction_powerFofanaWeight_le`, `eContFofanaNorm_maximalFunction_exponent_top_le`, `maximalFunction_bounded_nonvacuous_on_ball` |
| [`Papers/arxiv_2605_21670.lean`](Papers/arxiv_2605_21670/) | Root export module | Re-exports all four formalization modules |
