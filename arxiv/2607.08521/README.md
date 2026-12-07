# On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kuilong Yang, Zengfu Wang, and Hua Lan**, *"On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking"* (`arXiv:2607.08521v2`, `MPDA_Kuilong2025.tex`).

## Source & Attribution

- **Title**: *On the Convergence of Belief Propagation for Multipath Data Association in Target Tracking*
- **Author(s)**: Kuilong Yang, Zengfu Wang, Hua Lan
- **Copyright**: Copyright © 2026 Kuilong Yang, Zengfu Wang, Hua Lan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.08521 (`arXiv:2607.08521v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, factor graph decompositions, belief propagation operators, stopping criteria, contraction bounds, global convergence theorems, single-path reductions, radar evidence positivity models, and extended-object vs. multipath combinatorics in `MPDA_Kuilong2025.tex` (`arXiv:2607.08521v2`) are proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

Empirical Monte Carlo plots and runtime/OSPA benchmark tables in Section IV.B–C (`Fig. 2`–`Fig. 5`, `Table I`–`Table II`) report numerical simulation runs and are not formalized as theorem statements; the exact analytical OTHR surveillance volume and simulation evidence message definitions in Section IV.A–B (Eq. (19)) and their convergence instantiation are formalized in `Papers/arxiv_2607_08521/Convergence.lean`.

## Module Map

- **`Papers/arxiv_2607_08521/EventSpace.lean`** (Section II.A–B, Fig. 1):
  - `MPDAIndex`, `MPDAAssocMatrix`, `IsFeasibleMPDAEvent` (Eqs. (1)–(2)), `FeasibleMPDAEvent` (inhabited by `allMissed` and `singleAssoc`).
  - Variational log-potentials `MPDAVariationalParams`, partition function `mpdaPartitionFn` (`> 0`), event PMF `mpdaPMF` (Eq. (3)), factor graph decomposition `mpdaPMF_eq_factorization` (Eq. (4)), and variable/factor node counts.
- **`Papers/arxiv_2607_08521/BeliefPropagation.lean`** (Section II.C & Section III.A–B, Algorithm 1, Eq. (12)):
  - Positive evidence messages `MPDAEvidenceMessages`, synchronous constraint message updates `mpdaTargetUpdate` (Eq. (9)) and `mpdaMeasUpdate` (Eq. (10)), combined operator `mpdaCombinedUpdate` (Eq. (17)), and marginal beliefs `mpdaBelief` (Eq. (11)).
  - Algorithm 1 $L_\infty$ residual `mpdaIterResidual` and finite-step termination `exists_mpdaAlg1_terminates`, pseudo-target equivalences `mpdaPseudoTargetEquiv`, and logarithmic distance `mpdaLogDist` (Eq. (12)).
- **`Papers/arxiv_2607_08521/Contraction.lean`** (Section III.C, Proposition 1):
  - Williams–Lau contraction factor `mpdaContractionFactor`, canonical fractional reformulation (`mpdaTargetUpdate_eq_canonical_frac`, `mpdaMeasUpdate_eq_canonical_frac`), attained supremal box coefficients `mpdaSupCoeffM` (Eq. (15)) and `mpdaSupCoeffT` (Eq. (16)), and contraction bounds `mpda_message_contraction` (Eqs. (13)–(14)).
- **`Papers/arxiv_2607_08521/Convergence.lean`** (Section III.D & Section IV.A–B, Theorem 1, Remark 1, Eq. (19)):
  - Degenerate dimension cases ($X = 0 \lor Y = 0 \lor M = 0$, $Y = 1$, $X M = 1$), explicit two-step absorbing compact invariant box `mpdaInvariantBox` for $Y \ge 2$ and $X M \ge 2$, and global fixed-point convergence `mpda_bp_global_convergence` (Theorem 1).
  - Single-path reduction to two-way data association `mpdaBelief_eq_twoWayDA` (Remark 1) and OTHR simulation evidence model `mpdaSimulationEvidence` (Eq. (19)).
- **`Papers/arxiv_2607_08521/EOTComparison.lean`** (Section V):
  - Exact feasible event space cardinalities `card_feasibleEOTEvent_eq` (Eq. (20)) and `card_feasibleMPDAEvent_eq` (Eq. (21)), strict cardinality separation `9 ≠ 21` for $(2, 2, 2)$, virtual-path over-counting fiber cardinality `card_mpdaToEOTEvent_fiber`, slot-prior compensation `eot_slotPrior_compensation` (Eq. (22)), Poisson specialization `eot_poissonSlotComp3` (Eq. (23)), and non-separability across virtual paths `eot_countingWeight_not_separable`.
