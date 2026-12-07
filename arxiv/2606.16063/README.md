# Contested Cluster Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Contested Cluster Selectors: Local Ambiguity, Normal Forms, and Backtracking Cost in Random Constraint Satisfaction*
- **Author(s)**: Karthik Sheshadri
- **Copyright**: Copyright © 2026 Karthik Sheshadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.16063 (`arXiv:2606.16063v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, identities, propositions, observations,
theorems, and corollaries of Karthik Sheshadri's preprint `arXiv:2606.16063` in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero
extra axioms.

Empirical DPLL experiments, random-instance traces, and benchmark tables reported in Sections 4.3,
5.1–5.5 (including Empirical finding 5.1 on the unspecified seed-7 reference instance), 6.1, and
7.1 are computational observations rather than mathematical theorems and are not formalized. The
mathematical definitions of trace metrics, static contestedness, and the CCS enumeration heuristic
in Sections 4.1, 4.2, and 5.4 are formalized in full.

## Module Structure

- `Papers/arxiv_2606_16063/Defs.lean`: Solution sets, backbones, cluster-frozen selectors, local
  ambiguity (mutual information and total variation), local contestation, contested cluster
  selectors (Definitions 3.1–3.3 and Remark 3.4), DPLL trace metrics, static contestedness score,
  and selector-set enumeration (Sections 2.2, 3, 4, 5.4).
- `Papers/arxiv_2606_16063/Reduction.lean`: Standard variable-gadget plus clause-triangle Karp
  reduction from 3-SAT to Vertex Cover and Proposition 6.1 preserving non-backbone status and
  clause conflicts (Section 6.2).
- `Papers/arxiv_2606_16063/PolyEnum.lean`: Canonical binary encodings (`encodeOptBits`,
  `encodeUnaryBool`, `encodeSelectorSet`, `encodeSelectorAssign`), bounded powers of two
  (`cappedPow2`), and polynomial-time selector assignment enumeration (`nthSelectorAssign`,
  `computableInPolyTime_nthSelectorAssign`) supporting Section 8.
- `Papers/arxiv_2606_16063/XorGaussian.lean`: Variable-size XORSAT linear-system carrier
  (`XorInstance`), injective binary encoding (`encodeXor`), polynomial-time extractors, reduced row
  echelon form invariant (`GJInv`) for `PaperLib.Computability.binaryGaussJordanRun`, and
  executable polynomial-time free-coordinate selector (`xorFreeCols`) and affine decoder
  (`xorDecoderRaw`) supporting Section 8.2.
- `Papers/arxiv_2606_16063/ControlsAndUCSC.lean`: XORSAT affine normal form and Observation 7.1,
  2-SAT implication-graph backbone characterization and equality chain `F_n`, polynomial-time
  search and parametric safe coordinate exposers (Definitions 8.1–8.2), unavoidable contested
  selector cost `UCSC` via `IsLocallyContested` (Definition 8.3), and Schaefer polymorphism
  separation between 3-XORSAT and full 3-SAT (Sections 7–8).
- `Papers/arxiv_2606_16063/Feram.lean`: Free-order and ordered eraser RAMs (Definition 9.1),
  conditional min-entropy, Theorem 9.2 (deterministic and randomized ordered FERAM lower bounds),
  Corollary 9.3, and an exact tightness witness (Section 9).
- `Papers/arxiv_2606_16063/Sharpe.lean`: Mean, variance, and Proposition 11.1 showing magnitude
  invariance of the Sharpe ratio for two-point churn variables (Section 11).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2606_16063.*`) |
| :--- | :--- |
| Solution set & backbones (§2.2, L107–111) | `solSet`, `IsBackbone`, `IsNonBackbone` |
| Definition 3.1: Cluster-frozen selector (L131–142) | `IsClusterFrozenSelector`, `mutualInfo_ge_of_isClusterFrozenSelector`, `mutualInfo_selector_le_one`, `isNonBackbone_of_isClusterFrozenSelector` |
| Local ambiguity & TV estimator bound (§3.2, L148–156) | `IsLocallyUnreconstructableMI`, `IsLocallyUnreconstructableTV`, `localEstimator_le_half_add_half_tv` |
| Definition 3.2: Local contestation (L164–174) | `IsLocallyContested`, `isLocallyContested_iff_div`, `isLocallyContested_iff_mul` |
| Definition 3.3: Contested cluster selector (L176–178) | `IsContestedClusterSelector` |
| Remark 3.4: Separation from total variation (L180–182) | `exists_tv_zero_not_locallyContested`, `exists_contestedClusterSelector_with_tv_one` |
| DPLL trace metrics & static contestedness (§4.1–4.2, L188–215) | `DPLLTrace`, `meanChurn`, `conflictFreq`, `conflictIncidence`, `cwChurn`, `staticContestedness`, `staticContestedness_eq_min` |
| CCS enumeration heuristic (§5.4, L292–310) | `restrictCNF`, `ccsEnumeration_satisfiable_iff` |
| Proposition 6.1: 3-SAT → VC reduction preservation (L342–348) | `karpGraph`, `karp_satisfiable_iff_exists_feasibleCover`, `karp_satisfiable_iff_vertexCoverNum_le`, `karp_nonBackbone_iff_literal_true`, `karp_nonBackbone_iff_literalPair`, `karp_clauseConflict_forces_full_triangle`, `karp_clauseConflict_no_feasibleCover`, `karp_clauseConflict_iff_gadget_unsat` |
| XORSAT affine normal form (§7.1, L356–360) | `XorSystem`, `XorSystem.solSet_eq_affine`, `exists_xorsat_freeCoordinates` |
| Observation 7.1: Local silence vs. contestation (L366–368) | `xorUnitProp`, `xorUnitProp_eq_none_of_unassigned`, `xorsat_freeVar_locallySilent_witness` |
| 2-SAT implication graph & chain `F_n` (§7.2, L370–380) | `twoSAT_forcedFalse_iff`, `twoSAT_forcedTrue_iff`, `twoSAT_isNonBackbone_iff`, `equalityChain`, `equalityChain_eval_iff`, `equalityChain_solSet_card`, `equalityChain_isNonBackbone`, `equalityChain_tv_zero` |
| Definition 8.1: Search SCE & search equivalence (L385–389) | `SearchSCE`, `SearchSCE.decoder`, `searchFromSCE`, `searchFromSCE_sound_complete`, `searchFromSCEBounded`, `searchFromSCEBounded_computableInPolyTime`, `exists_polyTime_search_of_log_selector`, `trivialSearchSCEOfSearch`, `twoSATSearchSCE` |
| Definition 8.2: Parametric SCE & XORSAT instance (L391–393) | `ParametricSCE`, `XorInstance`, `xorFreeCols`, `xorDecoderRaw`, `xorFreeCols_card_eq_finrank_ker`, `xorsatParametricSCE`, `xorsatParametricSCE_selectorSet_card` |
| Definition 8.3: Unavoidable contested selector cost (L395–403) | `ResidualSelectorModel`, `ResidualSelectorModel.contestedCount`, `ucsc`, `expectedUCSC`, `ucsc_antitone`, `ucsc_eq_zero_iff`, `exists_ucsc_attained`, `ucsc_eq_zero_of_empty_decisions`, `xorsat_ucsc_zero` |
| Schaefer polymorphism separation (§8.1, L407–412) | `xorsat_hasSchaeferPolymorphism`, `threeSAT_not_hasSchaeferPolymorphism` |
| Definition 9.1: Free-order & ordered FERAM (L417–419) | `FreeOrderERAM`, `OrderedFERAM`, `FreeOrderERAM.runFrom_congr_on_rem`, `FreeOrderERAM.run_eq_toOrderedFERAM`, `freeOrderERAM_isOrderedFor_witness` |
| Theorem 9.2: Ordered FERAM lower bound (L423–451) | `condMinEntropy`, `condMinEntropy_le_avgCondMinEntropy`, `orderedFERAM_cond_success_le`, `orderedFERAM_success_le`, `orderedFERAM_success_le_of_avgCondMinEntropy`, `randomizedOrderedFERAM_success_le` |
| Corollary 9.3: Sub-1/2 success bound (L453–455) | `orderedFERAM_success_lt_half`, `randomizedOrderedFERAM_success_lt_half` |
| Proposition 11.1: Sharpe ratio magnitude invariance (L479–489) | `sharpeRatio`, `integral_of_hasLaw_bernoulliMeasure_churn`, `variance_of_hasLaw_bernoulliMeasure_churn`, `sharpeRatio_of_hasLaw_bernoulliMeasure`, `sharpeRatio_indep_of_churn_magnitude` |

## Formalization Notes

- **Sharpe ratio non-degeneracy (`Sharpe.lean`, `sharpeRatio_of_hasLaw_bernoulliMeasure`, `sharpeRatio_indep_of_churn_magnitude` vs. `main.tex:479–488`)**:
  Proposition 11.1 in the source paper writes `E[X] / √Var(X) = √(p / (1 - p))`, independent of
  `C`, leaving positivity of `C` and `p ∈ (0, 1)` implicit. Under Mathlib's totalized real division
  (`a / 0 = 0`) and `√(C²) = |C|`, if `C = 0` or `p ∈ {0, 1}` then `Var(X) = p(1 - p)C² = 0` so
  `sharpeRatio X P = 0` (whereas `√(p / (1 - p)) > 0` for `p ∈ (0, 1)`), and if `C < 0` then
  `sharpeRatio X P = -√(p / (1 - p))`. The formalized statements therefore include the sharp
  non-degeneracy hypotheses `0 < C` and `0 < (p : ℝ) < 1`.
- **2-SAT equality chain `F_n` (`ControlsAndUCSC.lean`, `equalityChain_solSet_card` vs. `main.tex:375–379`)**:
  The source paper considers `F_n` on `x_1, …, x_n` and states that it has two solutions `0^n` and
  `1^n`. At `n = 0`, `Fin 0 → Bool` has only `1` element (the empty assignment `0^0 = 1^0`), so
  `|Sol(F_0)| = 1 ≠ 2`. Consequently, `equalityChain_solSet_card` explicitly assumes `1 ≤ n`, while
  `equalityChain_eval_iff` and `equalityChain_isNonBackbone` hold for all `n : ℕ` without `1 ≤ n`.
- **Complexity-bounded SCEs and UCSC (`ControlsAndUCSC.lean`, `SearchSCE`, `ParametricSCE`, `xorsatParametricSCE`, `ucsc` vs. `main.tex:385–403`)**:
  Definitions 8.1 and 8.2 are formalized over variable-size instances with explicit binary encodings
  and `ComputableInPolyTime` runtime bounds on both preprocessing (`selectorSet_polyTime`) and
  decoding (`decoder_polyTime`). In particular, `exists_polyTime_search_of_log_selector` proves via
  bounded enumeration (`searchFromSCEBounded`) that `|S(I)| = O(log |I|)` yields a polynomial-time
  sound and complete search algorithm, `twoSATSearchSCE` exposes a zero-selector SCE over all
  `TwoSATInstance`s via `decTwoSAT` / `solveTwoSAT`, and `xorsatParametricSCE` constructs a
  computable polynomial-time parametric SCE over all `XorInstance`s (returning `none` when
  inconsistent via Gauss–Jordan elimination over `𝔽₂`). Definition 8.3 (`ucsc`) directly counts
  residual branching coordinates satisfying `IsLocallyContested` in a `ResidualSelectorModel`,
  valued in `ℕ∞` to avoid `sInf ∅ = 0` totalization when the procedure class is empty.

## Upstream Reuse

The formalization builds directly on canonical upstream libraries without duplicating them:

- `Mathlib`: `SimpleGraph.IsVertexCover`, `SimpleGraph.vertexCoverNum`, `SimpleGraph.IsNIndepSet`,
  `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.variance`, `ProbabilityTheory.HasLaw`,
  `AffineSubspace`, `ZMod 2`, `Module.Dual`, and `Module.finrank`.
- `TauCeti`: `TauCeti.Probability.variance_id_bernoulliMeasure`.
- `PaperLib`: `PaperLib.Computability.Complexity.PolynomialTime.*` (`boolToZMod2`,
  `binaryGaussJordanRun`, `binaryGaussJordanConsistent`),
  `PaperLib.Computability.Complexity.TwoSAT` (`TwoSATInstance`, `decTwoSAT`, `solveTwoSAT`), and
  `PaperLib.InformationTheory.Entropy.AverageMinEntropy` (`avgMinEntropy`).
- `Cslib` & `CslibFrontier`: `Cslib.Logic.PL.CNF`, `Cslib.Logic.PL.CNF.Implies`,
  `Cslib.Logic.PL.CNF.satisfiable_of_width_le_two`, `Cslib.Logic.PL.CSP.HasSchaeferPolymorphism`,
  `Cslib.Logic.PL.CSP.paritySem`, `Cslib.Probability.PMF.entropy`,
  `Cslib.Probability.PMF.conditionalEntropy`, `Cslib.Probability.PMF.mutualInfo`,
  `Cslib.Probability.PMF.minEntropy`, `Cslib.Probability.PMF.conditionalSnd`,
  `Cslib.Probability.PMF.instMetricSpace`, and `Computability.ComputableInPolyTime`.
