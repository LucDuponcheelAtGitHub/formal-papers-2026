# Compatible Bases and Actuator Scheduling (`arXiv:2610.03353v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dawid E. Kędzierski and Piotr Krasoń, *"Compatible Bases and Actuator
Scheduling"* (`arXiv:2610.03353v2`).

## Formalization Notes

- **Title**: *Compatible Bases and Actuator Scheduling*
- **Authors**: Dawid E. Kędzierski, Piotr Krasoń
- **Source Version**: `arXiv:2610.03353v2` (https://arxiv.org/abs/2610.03353)

None.

## Source & Attribution

- **Title**: *Compatible Bases and Actuator Scheduling*
- **Authors**: Dawid E. Kędzierski and Piotr Krasoń
- **Copyright**: Copyright © 2026 Dawid E. Kędzierski, Piotr Krasoń (retained under the Creative
  Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2610.03353 (`arXiv:2610.03353v2`, 2026-11-17)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/; full legal code at
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as
  set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2610.03353.lean` and
  `Papers/arxiv-2610.03353/*.lean`) and companion documentation (`README.md`) are an
  AI-generated formalization adapted from the source preprint by translating its mathematical
  definitions, algorithms, theorems, examples, and proofs into machine-checked Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This directory provides a complete, unconditional formalization of all mathematical results in
`arXiv:2610.03353v2` (Sections 2–11; Sections 1, 12, and 13 consist of introductory overview,
open extensions, and concluding summary) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). No external axiomatized theorems or open-conjecture hypotheses
are used, and all algebraic, control-theoretic, and algorithmic results hold over an arbitrary
field `L`.

## Module Structure & Section Mapping

- `Papers/arxiv-2610.03353.lean`: Top-level umbrella module re-exporting the entire formalization.
- `Papers/arxiv-2610.03353/TailRankProfile.lean` (**Sections 2 & 3**):
  - Horizontal block concatenation `Papers.arxiv_2610_03353.blockConcat`, rectangular tail matrices
    `Papers.arxiv_2610_03353.tailBlockMatrix` (Definition 2.1), descending tail column-space flag
    `Papers.arxiv_2610_03353.tailColSpace`, tail rank profile `Papers.arxiv_2610_03353.tailRankProfile` (Definition 2.2), and
    intrinsic block quotas `Papers.arxiv_2610_03353.blockQuota` ($r_k = w_k - w_{k+1} = \dim_L(W_k / W_{k+1})$).
  - Representative systems, bases of representatives `Papers.arxiv_2610_03353.IsRepBasis`, and flag-compatible
    bases of representatives `Papers.arxiv_2610_03353.IsCompatibleRepBasis` (Definition 3.1, Problem 3.4).
  - Necessity of tail and block counts (Proposition 3.1), characterization of flag compatibility
    by exact block quotas (Proposition 3.2), and trimming equivalence `Papers.arxiv_2610_03353.compatibleRepBasisTrimEquiv`
    to $B_{\mathrm{trim}} = B_{\ge k_0}$ at `Papers.arxiv_2610_03353.trimLevel` (Proposition 3.3).
- `Papers/arxiv-2610.03353/ActuatorScheduling.lean` (**Sections 4 & 9**):
  - Finite-horizon reachability slot blocks `Papers.arxiv_2610_03353.reachabilitySlotBlock` ($B_j = A^{N-j} G$) and
    equality of `Papers.arxiv_2610_03353.tailColSpace` with Kalman reachable subspaces `Matrix.reachableSubmoduleUpTo`.
  - Single-use actuator schedules `Papers.arxiv_2610_03353.singleUseInput` (Definition 4.1), terminal directions
    `Papers.arxiv_2610_03353.scheduleDirections`, terminal controllability `Papers.arxiv_2610_03353.IsTerminallyControllable`
    (Definition 4.2), and reachability-profile preservation `Papers.arxiv_2610_03353.IsReachabilityProfilePreserving`
    (Definition 4.3).
  - Two-actuator satellite thruster example (Example 4.1), canonical equivalence
    `Papers.arxiv_2610_03353.profilePreservingScheduleEquivCompatibleBasis` with compatible representative bases
    (Theorem 4.1), block-quota schedule characterization (Corollary 4.2), and the three-dimensional
    system $(A_0, G_0)$ comparing $\tau_{\mathrm{good}} = (3, 2, 3)$ against
    $\tau_{\mathrm{bad}} = (1, 2, 3)$ (Section 9).
- `Papers/arxiv-2610.03353/FutureRankPruning.lean` (**Sections 6.1–6.3**):
  - Partial selections $\sigma : \mathrm{Fin}\,d \to \mathrm{Option}\,(\mathrm{Fin}\,n)$,
    unassigned families `Papers.arxiv_2610_03353.unassignedFamilies`, partial block counts
    `Papers.arxiv_2610_03353.partialBlockCount`, selected tail sets `Papers.arxiv_2610_03353.partialTailSet` ($S_{\ge k}$), and
    admissible tail candidates `Papers.arxiv_2610_03353.futureTailCandidates` ($R_{\ge k}(S)$).
  - Future-rank pruning theorem `Papers.arxiv_2610_03353.not_exists_compatible_extension_of_finrank_lt`
    (Proposition 6.1), worked $d = 4, n = 3$ pruning instance (Example 6.1), sharpness witness
    showing necessity without sufficiency (Remark 6.1), Hall-type residual-capacity inequalities
    and bipartite matching equivalence (Section 6.2), and future-feasibility test
    `Papers.arxiv_2610_03353.IsFutureFeasible` (Algorithm 2).
- `Papers/arxiv-2610_03353/DepthFirstSearch.lean` (**Sections 5, 6.4, 7 & 8**):
  - Trimmed nonzero candidate lists `Papers.arxiv_2610_03353.candidateBlocks` / `Papers.arxiv_2610_03353.candidateList` in decreasing
    block order and stable fail-first ordering `Papers.arxiv_2610_03353.failFirstOrder` /
    `Papers.arxiv_2610_03353.orderedCandidateLists` (Section 5).
  - Baseline depth-first search `Papers.arxiv_2610_03353.baselineDFS` / `Papers.arxiv_2610_03353.baselineSearch` (Algorithm 1) and
    reachability-aware search `Papers.arxiv_2610_03353.modifiedDFS` / `Papers.arxiv_2610_03353.modifiedSearch` (Section 6.4), with
    recursive call depth profiles and future-rank pruning counters.
  - Soundness, completeness, and exact solution agreement of both algorithms (Theorem 7.1),
    control-system specialization (Corollary 7.2), and combinatorial node-count bounds (Section 8).
- `Papers/arxiv-2610.03353/KroneckerFamily.lean` &
  `Papers/arxiv-2610_03353/ExponentialSeparation.lean` (**Sections 10 & 11**):
  - Kronecker-product family $A_m = I_m \otimes A_0$, $\widetilde{G}_m = I_m \otimes G_0$,
    actuator-type permutation `Papers.arxiv_2610_03353.expSepColPerm` ($\pi_m$), permuted input matrix
    `Papers.arxiv_2610_03353.expSepG` ($G_m$), direct-sum column formulas, tail rank profile $(3m, 3m, 2m)$, block
    quotas $(0, m, 2m)$, and trimming level $k_0 = 2$ (0-based `1`).
  - Exact depth profiles and visited-node separation $N_{\mathrm{base}}(m) = 3 \cdot 2^m + m - 2$
    versus $N_{\mathrm{future}}(m) = 3m + 1$ with $m$ future-rank pruning events for every
    $m \ge 1$ (Proposition 10.1), state-dimension $d = 3m$ formulas, and exact verification of all
    Table 1 benchmark rows ($m = 1, \ldots, 8$) and $m = 4$ depth profiles (Section 11).
