# Formalization of *The Capacity of the Relay Channel* (`arXiv:2609.15709v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jonathan Ponniah, *The Capacity of the Relay Channel*
(`arXiv:2609.15709v2`), developed strictly inside `namespace Papers.arxiv_2609_15709` and verified
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and
no external axiomatized theorems.

All definitions, typicality concentration and volume-exponent bounds, the point-to-point discrete
memoryless channel converse, and the discrete relay channel model and rate comparisons of
Sections 2–4 are formalized (incorporating the local statement repairs documented in
[Formalization Notes](#formalization-notes) below). Every compiled lemma, theorem, and corollary
in `arXiv:2609.15709v2` is accounted for in Lean: Lemma 1, Theorems 1–3, and Corollaries 1–4
are proved positively, and Theorem 4 (Section 4, `mainresult.tex:133-136`) — which
fails on finite deterministic discrete memoryless relay channels — is formally negated under
standard Lean axioms together with counterexamples to the key steps of its Section 5 proof
(with no conditional `(hFalse : ...) → MainThm` wrappers; see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The Capacity of the Relay Channel*
- **Author(s)**: Jonathan Ponniah
- **Copyright**: Copyright © 2026 Jonathan Ponniah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15709 (`arXiv:2609.15709v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Canonical Shared Carriers

Statements and proofs build directly on canonical shared definitions:

- `PaperLib.InformationTheory.ChannelCapacity.Defs`: `DiscreteChannel`, `channelJointPMF`,
  `channelOutputPMF`, `channelMutualInfo`, `infoCapacity`, `dmcExtend`, `ChannelBlockCode`,
  `codeWordError`, `maxBlockError`, `IsAchievableMaxRate`, `operationalMaxCapacity`.
- `PaperLib.InformationTheory.ChannelCapacity.CodingTheorem`: `isAchievableMaxRate_of_lt_infoCapacity`,
  `bddAbove_isAchievableMaxRate`, `isAchievableMaxRate_zero`.
- `PaperLib.InformationTheory.Entropy.Shannon`,
  `PaperLib.InformationTheory.Entropy.Conditional`, and
  `PaperLib.InformationTheory.Entropy.DiscreteBits`: `pmfShannonEntropyReal`,
  `entropyRVBits`, `condEntropyRVBits`, `condMutualInfoRVBits`, and discrete mutual-information
  identities.
- `TauCeti.Probability.ProbabilityMassFunction.Finite`: finite PMF normalization and marginal APIs.

## Module Structure

- [`Papers/arxiv_2609_15709.lean`](Papers/arxiv_2609_15709/) — top-level module importing all eight
  submodules.
- [`Typicality.lean`](Papers/arxiv_2609_15709/Typicality.lean) — symbol counts, sampled codeword positions, conditional
  sequence measures, Chebyshev concentration of `condTypicalSet` (`tendsto_condTypicalSet_prob`)
  and `sampledCondTypicalSet` (`tendsto_sampledCondTypicalSet_prob`,
  `tendsto_sampledCondTypicalSet_sampledProb`), and `sharpCondTypicalSet`.
- [`SharpTypicality.lean`](Papers/arxiv_2609_15709/SharpTypicality.lean) — empirical type distributions and entropies,
  pointwise probability upper bounds, and sharp conditional typicality volume bounds.
- [`MarginalTypicality.lean`](Papers/arxiv_2609_15709/MarginalTypicality.lean) — centered marginal typicality
  `marginalTypicalSet`, sharp volume bounds, `condTypicalSet_subset_marginalTypicalSet`, and
  Section 2 counterexamples.
- [`PointToPointDMC.lean`](Papers/arxiv_2609_15709/PointToPointDMC.lean) — codeword types, `(n + 1)^|X|` type counting,
  significant-type subcodebook selection, simplex convergence, and the point-to-point channel capacity
  proof (`operationalMaxCapacity_eq_infoCapacity_section3`).
- [`RelayChannel.lean`](Papers/arxiv_2609_15709/RelayChannel.lean) — `DiscreteRelayChannel`, `CausalRelayEncoder`,
  `RelayCode`, `relayCapacity`, `CFScheme`, Bayes-repaired conditional distributions, and
  counterexamples to the literal formulas at `mainresult.tex:15,20,22,107`.
- [`RelayRates.lean`](Papers/arxiv_2609_15709/RelayRates.lean) — base-2 conditional entropy/mutual information via
  `DiscreteBits`, pure-`PMF` bridges to `channelMutualInfo`, `IndFeasible`, `CorFeasible`
  (`cfJointPMF_eq_forJointPMF_of_isCorScheme`, `corFeasible_iff_entropy_ge`), `CEGFeasible`,
  `decodeForwardRate`, `cutSetBound`, `coverElGamalCFRate`, alphabet-cardinality invariance
  (`uncoordinatedCFRate_eq_sSup_card`, `coordinatedCFRate_eq_sSup_card`), rate comparisons, and
  literal `mainresult.tex:109` counterexample.
- [`SwitchChannelUpperBounds.lean`](Papers/arxiv_2609_15709/SwitchChannelUpperBounds.lean) — `coherentSwitchChannel`,
  block-Markov coding achievability `Real.logb 2 k + 1 ≤ relayCapacity`, `forJointPMF_eq_product`,
  `forJointPMF_condMutualInfo_yhat_yr_eq_zero`, and uniform upper bounds on `decodeForwardRate`,
  `coordinatedCFRate`, and `uncoordinatedCFRate`.
- [`RelayCapacityDisproof.lean`](Papers/arxiv_2609_15709/RelayCapacityDisproof.lean) — refutation of Theorem 4
  (`not_relayChannelCapacity_eq_max`, `exists_deterministic_relayChannel_capacity_gt_max`,
  `exists_deterministic_relayChannel_capacity_gt_max_literal`), non-vacuity witness
  `coherentSwitchChannel_nonvacuous`, and Section 5 counterexamples (`eq210JointPMF`,
  `exists_eq210_drops_sourceRelayDependence`,
  `exists_detCompressionMap_markovOrbit_concentration_failure`).

## Formalization Notes

This section records the mathematical statement discrepancies observed between the compiled LaTeX
source of Jonathan Ponniah, *The Capacity of the Relay Channel* (`arXiv:2609.15709v2`,
https://arxiv.org/abs/2609.15709) and their Lean 4 formalizations under
`namespace Papers.arxiv_2609_15709` (verified under standard Lean axioms `propext`,
`Classical.choice`, and `Quot.sound`). Source locations below of the form `<file>.tex:<line>`
refer to line numbers in the `arXiv:2609.15709v2` LaTeX source files.

### 1. Theorem 4 (Section 4, `mainresult.tex:133-136`, `arXiv:2609.15709v2`)

- **Compiled statement**: For every discrete memoryless relay channel `W`,
  `C(W) = max {R_DF(W), R_{U-CF}(W), R_{C-CF}(W)}`.
- **Counterexample**: Consider the finite deterministic relay channel
  `Papers.arxiv_2609_15709.coherentSwitchChannel 64` on finite nonempty alphabets
  `X_s = Fin 64 × Fin 64 × Bool`, `X_r = Y_r = Fin 64`, `Y_d = Option (Fin 64) × Bool`,
  mapping `(u_prev, u_curr, v)` and `x_r` to `(u_curr, (if u_prev = x_r then some u_prev else none, v))`.
  - Block-Markov partial decode-forward coding (`u_curr` decoded cleanly by the relay and relayed
    in the next block to match `u_prev`, while `v` is sent directly) achieves zero-error rate
    `7 ≤ relayCapacity (coherentSwitchChannel 64)` (`log_two_coh_add_one_le_relayCapacity`).
  - Conversely, all three single-letter formulas are bounded strictly below `7`:
    - `decodeForwardRate (coherentSwitchChannel 64) ≤ 6` (`decodeForwardRate_coh_le`), since
      `I(X_s ; Y_r | X_r) ≤ H(Y_r | X_r) ≤ log_2 64 = 6`.
    - `coordinatedCFRate (coherentSwitchChannel 64) ≤ 2` (`coordinatedCFRate_coh_le`), since
      under `forJointPMF`, `\hat{Y}_r` is conditionally independent of `(X_s, Y_r, Y_d)` given `X_r`
      (`forJointPMF_eq_product`), leaving at most `H(Y_d | X_r) ≤ 2` bits (`pmfCondMutualInfo_coh_for_le_two`).
    - `uncoordinatedCFRate (coherentSwitchChannel 64) ≤ (5 / 2) / Real.log 2 + 1 < 6`
      (`uncoordinatedCFRate_coh_le`), by the Markov chain `(X_s, Y_d) — (Y_r, X_r) — \hat{Y}_r`
      together with independent inputs (`IsIndScheme`) and Cauchy–Schwarz on the switch mass.
- **Lean negation declarations**:
  - `Papers.arxiv_2609_15709.not_relayChannelCapacity_eq_max` (negation of the universal claim)
  - `Papers.arxiv_2609_15709.exists_deterministic_relayChannel_capacity_gt_max` (concrete gap
    `max {R_DF, R_{U-CF}, R_{C-CF}} + 1 ≤ C(W)`)
  - `Papers.arxiv_2609_15709.exists_deterministic_relayChannel_capacity_gt_max_literal` (same
    separation under the literal swapped feasibility predicates at `mainresult.tex:107,109`)
  - `Papers.arxiv_2609_15709.coherentSwitchChannel_nonvacuous` (standing-hypothesis non-vacuity
    witness: all alphabet cardinalities `≥ 2`, `0 < R_DF`, `IndFeasible` inhabited with `0 < R_{U-CF}`,
    `CorFeasible` inhabited with `0 < R_{C-CF}`, and `7 ≤ C(W)`)
- **Downstream Section 5 proof steps depending on Theorem 4**: Because Theorem 4 fails on finite
  deterministic relay channels and its Section 5 proof relies on the steps in Section 2 below,
  the dependent Section 5 outer-bound argument (`capacityoftherelatychanneltake2.tex:1-15`,
  `thesetuptake2.tex:1-42`, `themainargumenttake2.tex:1-257`, `wrapup.tex:1-68`) and Section 5
  achievability argument (`capacityoftherelatychanneltake2.tex:16-17`, `achievabilitytake2.tex:1-75`,
  `arXiv:2609.15709v2`) contain no theorem, lemma, or corollary statements beyond Theorem 4 and
  are accounted for via the formal counterexamples and negation above, with no conditional
  `(hFalse : ...) → MainThm` wrappers. Every compiled theorem, lemma, and corollary in the paper
  (Lemma 1, Theorems 1–3, Corollaries 1–4 proved positively; Theorem 4 formally negated) is
  accounted for in Lean.

### 2. Supporting Section 5 Step Discrepancies (`arXiv:2609.15709v2`)

1. **Step MA-6 Joint-Distribution Factorization (`themainargumenttake2.tex:210`, `arXiv:2609.15709v2`)**:
   - *Compiled statement*: The displayed factorization in Step MA-6 (`themainargumenttake2.tex:210`)
     defines the joint distribution
     `p^{(n_k)}(x_s, x_r, y_r, \hat{y}_r) = p^{(n_k)}(y_r | \hat{y}_r, x_r) p(\hat{y}_r | x_r) p(x_s, x_r)`.
   - *Discrepancy*: This factorization forces the Markov chain `X_s — X_r — (Y_r, \hat{Y}_r)`,
     making `I(X_s ; Y_r, \hat{Y}_r | X_r) = 0` identically for every scheme
     (`Papers.arxiv_2609_15709.eq210JointPMF_condMutualInfo_eq_zero`)
     and discarding all source–relay channel dependence, as demonstrated on the noiseless channel
     `W xs _ := PMF.pure (xs, xs)` (`Papers.arxiv_2609_15709.exists_eq210_drops_sourceRelayDependence`).
2. **Deterministic Compression Maps and Compression-Orbit Concentration (`themainargumenttake2.tex:199,228-251`, `arXiv:2609.15709v2`)**:
   - *Compiled statement*: An arbitrary deterministic mapping `\hat{f}_r : y_r ↦ \hat{y}_r`
     (`themainargumenttake2.tex:199`) is asserted to yield compressions with uniform-order mass
     `2^{-n_k H(\hat{Y}_r | X_r)}` (`themainargumenttake2.tex:228`) and Markov-lemma compression orbits
     of size `2^{n_k H(\hat{Y}_r | X_s, X_r)}` (`themainargumenttake2.tex:242-251`).
   - *Discrepancy*: Even a constant map `fHat _ := y₀` onto a single sharply typical sequence
     `y₀ ∈ T^{(n)}_*(Y)` satisfies every range condition while collapsing the image cardinality to `1`
     and concentrating pushforward mass `1` on `{y₀}`
     (`Papers.arxiv_2609_15709.exists_detCompressionMap_markovOrbit_concentration_failure`).
3. **Forward-Joint Conditional Independence (`achievabilitytake2.tex:72`, `arXiv:2609.15709v2`)**:
   - *Compiled statement*: Achievability step `achievabilitytake2.tex:72` uses the rate threshold
     `R_r < I(\hat{Y}_r ; Y_r | X_r)` with forward-channel construction from `forJointPMF`.
   - *Note*: Under `forJointPMF`, `\hat{Y}_r` is conditionally independent of `(X_s, Y_r, Y_d)` given
     `X_r` (`forJointPMF_eq_product`), forcing `I_{\mathrm{for}}(\hat{Y}_r ; Y_r | X_r) = 0` identically
     (`Papers.arxiv_2609_15709.forJointPMF_condMutualInfo_yhat_yr_eq_zero`).

### 3. Section 2–4 Local Discrepancies and Repairs (`arXiv:2609.15709v2`)

All remaining claims in Sections 2–4 admit clean local repairs and are formalized in full:

1. **Zero-entry channel sequence lower mass bound (`typicalsequences.tex:243,314`, `arXiv:2609.15709v2`)**:
   The strict lower bound `2^{-n(H + K ε_n)} < μ(y)` fails when a channel has a zero transition
   `W a b₀ = 0` (`exists_zeroEntryChannel_lowerMassBound_false`).
   *Repair*: `SharpTypicality.lean` and `MarginalTypicality.lean` use the upper bound
   `condSeqProb_le_exp_neg_typeCondEntropy` and derive the lower volume bound directly from total
   typical-set mass `1 - δ < condSeqSetProb` combined with the pointwise upper bound.
2. **Slack sign in volume bounds (`typicalsequences.tex:253,324`, `arXiv:2609.15709v2`)**:
   The definition `α_n := K ε_n + (1/n) log_2 (1 - δ_n)` contributes a negative logarithmic term,
   and on a deterministic singleton channel `(1/n) log_2 |T_*| = 0 > H^{(n)} + α_n`
   (`exists_zeroEntropyChannel_signError_false`).
   *Repair*: Negating the logarithm term (`-Real.log (1 - min (δ n) (1/2)) / (n * Real.log 2)` plus
   slack) makes `α_n > 0` and establishes `exists_vanishing_volume_sharpCondTypicalSet` and
   `exists_vanishing_volume_sharpMarginalTypicalSet`.
3. **Uncentered marginal typicality definition (`typicalsequences.tex:263,282,308`; `thepointtopointdiscretememorylesschannel.tex:104`, `arXiv:2609.15709v2`)**:
   The display at `typicalsequences.tex:263` defines `T^{(n)}_ε(Y_d) := {y : N(a | y) / n < ε}`
   without centering at `p^{(n)}_Y(a)`. On `Bool` with `ε ≤ 1/2`, the set is empty
   (`exists_marginalTypicalSetLiteral_empty`), refuting the literal uncentered forms of Theorem 2
   (`typicalsequences.tex:282`, `not_measureOfAMarginalTypicalSet_literal`), Corollary 4
   (`typicalsequences.tex:308`, `not_volumeOfMarginalYInducedByType_literal`), and the typical-set
   inclusion (`thepointtopointdiscretememorylesschannel.tex:104`,
   `exists_condTypicalSet_not_subset_marginalTypicalSetLiteral`).
   *Repair*: `marginalTypicalSet` centers `|(symbolCount b y : ℝ) / n - p^{(n)}_Y(b)| < ε`,
   establishing `tendsto_marginalTypicalSet_prob`, `exists_vanishing_sharpMarginalTypicalSet_prob`,
   `exists_vanishing_volume_sharpMarginalTypicalSet`, and `condTypicalSet_subset_marginalTypicalSet`.
4. **Polynomial type-count bound (`thepointtopointdiscretememorylesschannel.tex:38`, `arXiv:2609.15709v2`)**:
   The literal bound `n^{K_T}` gives `1^{K_T} = 1 < 2 = |Bool|` at `n = 1`
   (`exists_natPow_typeCount_lt_at_one`).
   *Repair*: `(n + 1)^{|X|}` (`card_range_codewordType_le`) holds for all `n ≥ 0` and yields the
   same logarithmic decay in `operationalMaxCapacity_eq_infoCapacity_section3`.
5. **Compression-channel normalizations (`mainresult.tex:15,20,22`, `arXiv:2609.15709v2`)**:
   In the reverse-compression display at `mainresult.tex:15` (`forReverseCompressionRaw`), the
   denominator sums over `(x_s, \hat{y}_r, y_d)` instead of `(x_s, y_r, y_d)`; in the
   forward-compression displays at `mainresult.tex:20,22` (`forForwardCompressionRaw`,
   `cfForwardCompressionRaw`), the denominators sum over `(x_s, x_r, y_r)` instead of `(x_s, \hat{y}_r)`
   and sum over the free index `x_r`, so none of the three formulas sums to `1`
   (`exists_forReverseCompressionRaw_sum_ne_one`, `exists_forForwardCompressionRaw_sum_ne_one`,
   `exists_cfForwardCompressionRaw_sum_ne_one`).
   *Repair*: `relayMarginalRelayChannel` and `bayesPosterior` normalize via exact Bayes conditioning,
   defining valid joint distributions `forJointPMF` and `cfJointPMF`.
6. **Transposed feasibility constraints (`mainresult.tex:107,109`, `arXiv:2609.15709v2`)**:
   The display at `mainresult.tex:107` assigns `P ∈ \mathcal{P}_{\mathrm{ind}}` to
   `\mathcal{P}_{\mathrm{cor-feasible}}` and the display at `mainresult.tex:109` assigns
   `P ∈ \mathcal{P}_{\mathrm{cor}}` to `\mathcal{P}_{\mathrm{ind-feasible}}`
   (`exists_corFeasibleLiteral_not_correlated`, `exists_indFeasibleLiteral_not_independent`).
   *Repair*: `CorFeasible` requires `IsCorScheme W P` and `IndFeasible` requires `IsIndScheme P`.
   As proved in `exists_deterministic_relayChannel_capacity_gt_max_literal`, Theorem 4 also fails
   under the literal transposed conditions.
