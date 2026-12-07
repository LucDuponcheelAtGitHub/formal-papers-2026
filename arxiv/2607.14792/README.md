# On the Degree Distribution of Large Tentacular Bienaymé–Galton–Watson Trees

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vanessa Dan, *"On the degree distribution of large tentacular Bienaymé--Galton--Watson trees"* (`arXiv:2607.14792v1`).

## Source & Attribution

- **Title**: *On the degree distribution of large tentacular Bienaymé-Galton-Watson trees*
- **Author(s)**: Vanessa Dan
- **Copyright**: Copyright © 2026 Vanessa Dan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14792 (`arXiv:2607.14792v1`); arXiv math.PR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, constructions, lemmas, propositions, theorems, and corollaries of `main.tex` (`arXiv:2607.14792v1`) are formalized and proved completely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, custom axioms, or unproved external hypotheses.

Canonical shared definitions and background theorems are imported from:
- **`Mathlib`**: `ProbabilityTheory.poissonMeasure`, `ProbabilityTheory.geometricMeasure`, `ProbabilityTheory.binomial`, `MeasureTheory.ProbabilityMeasure`, `MeasureTheory.eLpNorm`, `Nat.stirlingSecond`.
- **`TauCeti`**: `TauCeti.Probability.pgf`.
- **`PaperLib`**:
  - `PaperLib.Probability.BranchingProcess.LukasiewiczWalk`
  - `PaperLib.Probability.BranchingProcess.Semigroup`
  - `PaperLib.Probability.BranchingProcess.OrderedTreeLukasiewicz` (rooted ordered Ulam–Harris trees, Łukasiewicz walk bijection `orderedTreeLukasiewiczEquiv`, Kemperman cycle lemma `existsUnique_cyclicShift_isLukasiewiczWalkPath`, and reduced trees `reducedOrderedTree`)
  - `PaperLib.Probability.RandomWalk.TiltedGenFun` (generating-function calculus, exponential tilting, saddlepoint existence and asymptotics)
  - `PaperLib.Probability.RandomWalk.TiltedLocalLimit` (uniform sub-Gaussian local limit theorem for sublinear sums)
  - `PaperLib.Probability.RandomWalk.TiltedShiftLimit` (shifted saddlepoint stability and local limit corollaries)

## Module Map & Paper Correspondence

| Module | Source Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2607_14792.lean` | Paper root | Re-exports all 12 leaf modules |
| `Defs.lean` | Sec. 1, Sec. 2.2, Sec. 3, Sec. 4.1.2 | `SublinearLeafRegime`, `HasPosBinaryOffspring`, `BGWSpace`, `bgwMeasure`, `condBGWMeasure`, `treePhi`, `treeDegMax`, `stepLaw`, `nonnegStepLaw`, `truncStepLaw`, `sublinearLeafRegime_binaryOffspring_sqrt` |
| `Decomposition.lean` | Sec. 2.2 (`propcodingluka`, `consequencecyclelemma`, `classiquedecomposition`) | `partialSumWalk`, `treeStepsEquiv`, `propcodingluka`, `consequencecyclelemma`, `nonLeafTuple`, `classiquedecomposition` |
| `ConditionedExpectations.lean` | Cor. 2.8 (`propTW`), Eqs. `(espcond)`, `(eqdegmaxR)`, `(eqdegRm)`, `(espcarré)`, `(eqesp_r)` | `bgwSizeLeavesEvent_prob_eq`, `eventually_bgwSizeLeavesEvent_pos`, `condBGWMeasure_integral_descFactorial_treePhi`, `condBGWMeasure_treePhi_eq_and_treeDegMax_le_eq`, `condBGWMeasure_treeDegMax_le_eq` |
| `WalkBridge.lean` | Sec. 2.2 (`thKM`, `corKM` (ii)–(iii)) | `pi_real_sum_eq_infinitePi`, `eventually_pi_prob_shift_le`, `tendsto_pi_prob_shift_asymp` |
| `SaddleGenFun.lean` | Sec. 4.1.1–4.1.2 (`secW'`, `secWd`, `(formule_b)`) | `nonnegGenFun`, `truncGenFun`, `nonnegInvTilt`, `truncInvTilt`, `iteratedDeriv_nonnegInvTilt_eq_truncInvTilt`, `iteratedDeriv_truncInvTilt_sub_nonnegInvTilt`, `exists_nonneg_and_trunc_saddlepoint` |
| `PolyBootstrapping.lean` | Sec. 4.1.1–4.1.2 (`(eqb_n)`, `(eqb_nordred)`, `(eqb_ordre_d-1)`, `(eqbdnordred)`) | `HasPolyExpansion`, `comp_polyExpansion`, `compPolyCoeff_comparison`, `exists_saddlepoint_polyExpansion`, `exists_nonneg_and_trunc_saddlepoint_polyExpansion` |
| `SaddleLogCoeffs.lean` | Sec. 4.1.1–4.1.2 (`(defalpha)`, `(defbeta)`) | `nonnegSaddleCoeff_one_eq`, `truncLogGenCoeff_sub_nonnegLogGenCoeff`, `truncLogSaddleCoeff_sub_nonnegLogSaddleCoeff`, `log_saddlepoint_cancellation` |
| `SaddleExpansion.lean` | Sec. 4.1.3, 4.2, 4.3 (`(eqWd-W-Gd-G)`, `(eqb_n1)`) | `tendsto_saddlepoint_ratio_critical`, `tendsto_saddlepoint_ratio_subcritical`, `tendsto_saddlepoint_div_k_div_n_ratio`, `tendsto_saddlepoint_moment_factor`, `tendsto_saddlepoint_second_moment_ratio` |
| `ReducedTree.lean` | Sec. 3 (`prop_deg_Rnk`, `prop_size_R`), Thm. 1.1 (`Th_size_R`) | `reducedTree`, `reducedTreeCard`, `reducedTreePhi`, `tendsto_condBGWMeasure_sum_mul_reducedTreePhi_ge`, `tendsto_condBGWMeasure_reducedTreePhi_two_div`, `tendsto_condBGWMeasure_reducedTreeCard_div`, `tendsto_condBGWMeasure_treePhi_two_div`, `tendsto_condBGWMeasure_treePhi_one_sub` |
| `DegreesMaxPoisson.lean` | Sec. 4.1.3, 4.2, Thm. 1.2(1)–(2) (`Th_degrees`) | `tendsto_condBGWMeasure_treeDegMax_le`, `tendsto_condBGWMeasure_treePhi_eq_and_treeDegMax_le`, `tendsto_condBGWMeasure_treePhi_eq`, `condBGWProbMeasure`, `tendsto_condBGWMeasure_map_treePhi_poissonMeasure` |
| `DegreesLp.lean` | Sec. 4.3 (`cvg_en_proba`, `borneLp`), Thm. 1.2(3) (`Th_degrees`) | `tendsto_condBGWMeasure_descFactorial_treePhi`, `tendsto_condBGWMeasure_treePhi_in_prob`, `tendsto_condBGWMeasure_integral_treePhi_pow`, `bddAbove_condBGWMeasure_integral_treePhi_pow`, `tendsto_condBGWMeasure_treePhi_Lp_integral`, `tendsto_condBGWMeasure_treePhi_eLpNorm` |
| `DegreeCorollaries.lean` | Sec. 1 (lines 73–95) | `tendsto_condBGWMeasure_treeDegMax_le_succ`, `tendsto_condBGWMeasure_intermediate_treePhi_eLpNorm`, `tendsto_condBGWMeasure_intermediate_treePhi_Lp`, `tendsto_condBGWMeasure_geometric_poisson`, `tendsto_condBGWMeasure_geometric_Lp`, `tendsto_condBGWMeasure_poisson_poisson`, `tendsto_condBGWMeasure_poisson_Lp`, `geometric_half_sqrt_witness`, `poisson_one_supercritical_witness` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2607_14792'
lake exe axioms --module 'Papers.arxiv_2607_14792'
```
