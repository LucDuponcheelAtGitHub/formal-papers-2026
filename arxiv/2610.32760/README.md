# Polarization on Bounded Euclidean Spaces and More General Compact Groups (`arXiv:2610.32760v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, lemmas, main finite-blocklength polarization rate theorem, and analytical examples in:

> Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, and Aaron B. Wagner, *Polarization on Bounded Euclidean Spaces and More General Compact Groups*, `arXiv:2610.32760v1` (2026).

## Source & Attribution

- **Title**: *Polarization on Bounded Euclidean Spaces and More General Compact Groups*
- **Author(s)**: Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner
- **Copyright**: Copyright © 2026 Sharang M. Sriramu, Lampros Gavalakis, Ioannis Kontoyiannis, Aaron B. Wagner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.32760 (`arXiv:2610.32760v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations compile **unconditionally** under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero megatheorem axioms, and zero unproved conjecture or preprint hypotheses:

- **Unconditional compact-group entropy-jump foundation**: The paper's main proof invokes Theorem 2.10 of Gavalakis, Kontoyiannis, Sriramu, and Wagner (`arXiv:2608.22534`, 2026), a quintic entropy-jump inequality for convolutions on connected, compact, second-countable abelian topological groups. That inequality is proved unconditionally in `PaperLib` (`PaperLib.InformationTheory.gavalakisEntropyJumpHypothesis_of_connected`) from continuous Pollard–Kemperman sumset bounds, Hellinger–KL small-entropy bounds, symmetric decreasing rearrangement on the circle `AddCircle (1 : ℝ)`, and circular convolution entropy jumps, and is discharged automatically inside `Channel.stepwise_negEntropy_jump`, `stepwise_bound` (Lemma 5), `polar_rate_bound`, `thm_main` (Theorem 1), `ae_tendsto_negEntropyWalk_zero`, `not_unifIntegrable_negEntropyWalk`, `not_uniformIntegrable_negEntropyWalk` (Remark 4), and `thm_main_additiveCosine`.
- **Formalized results**: Normalized Haar differential entropy and convolution monotonicity on compact groups, the pairwise polarizing transform `(W₀, W₁) ← W` (Definition 2), chain-rule entropy conservation `h(W₀) + h(W₁) = 2 h(W)`, the binary channel tree and martingale convergence of `(I_k)_{k ≥ 0}` (Lemma 3), the stepwise entropy-jump bound (Lemma 5), Arıkan's polar transform `U^N = Y^N B_N [[1,0],[1,1]]^{\otimes n}` and synthetic subchannel identification, the finite-blocklength polarization rate bound (Theorem 1), almost-sure convergence to `0` with failure of `L¹` and uniform integrability (Remark 4), the Section V additive cosine channel specialization (`thm_main_additiveCosine`), mutual information identity, joint non-vacuity and `α = 1 / 2` jump witnesses, recursive degree-`N` Fourier parameterization of `additiveCosineChannel` subchannel densities, and the half-circle `Ω(1 / log N)` slow-polarization lower bound all hold unconditionally under standard Lean axioms.
- **Empirical figures**: Monte Carlo simulation curves in Section V (`Figures 1–2`) illustrate numerical experiments rather than mathematical theorems; every mathematical definition, lemma, proposition, theorem, remark, and analytical example in the paper is formalized.

## Module Map

- `Papers/arxiv_2610_32760/PairwiseTransform.lean`: Definition 2 (`(W₀, W₁) ← W`), standard Borel channel disintegration (`Channel.ofJoint`), chain-rule entropy conservation (`entropy_zeroChannel_add_oneChannel`), and data processing (`entropy_le_zeroChannel`).
- `Papers/arxiv_2610_32760/ChannelTree.lean`: recursive binary channel tree (`Channel.treeChannel`), uniform Bernoulli negentropy walk (`negEntropyWalk`), Lemma 3 (`martingale_negEntropyWalk`, `ae_tendsto_negEntropyWalk`), and unconditional Lemma 5 (`stepwise_bound`).
- `Papers/arxiv_2610_32760/PolarButterfly.lean`: recursive butterfly polar transform (`polarTransform`) and index-splitting equivalences (`splitEquiv`, `pairEquiv`, `halfSumEquiv`).
- `Papers/arxiv_2610_32760/PolarMatrix.lean`: bit-reversal permutation (`bitRevPerm`), Kronecker polar matrix (`arikanG2`, `arikanMatrix`), matrix-product identity (`polarTransform_eq_matrix_mul`), and measurable group automorphism (`polarTransformEquiv`).
- `Papers/arxiv_2610_32760/PolarTransform.lean`: MSB-first binary indexing (`bitsOfFin`), channel equivalence (`Channel.Rel`), subchannel identification (`jointSubchannel_negEntropy_eq_treeChannel`), and target identity (`target_prob_eq_card_div`).
- `Papers/arxiv_2610_32760/MainTheorem.lean`: bounded stopping-time optional stopping (`integral_stoppedWalk`), increment orthogonality (`sum_sq_stoppedWalk_increments_le`), unconditional Theorem 1 (`thm_main`), and unconditional Remark 4 (`ae_tendsto_negEntropyWalk_zero`, `not_tendsto_eLpNorm_negEntropyWalk`, `not_uniformIntegrable_negEntropyWalk`).
- `Papers/arxiv_2610_32760/Examples.lean`: Section V additive cosine channel `Y = X + Z mod 1` on `AddCircle (1 : ℝ)` (`additiveCosineJoint`), finite differential entropy (`additiveCosine_entropy_ne_bot`), unconditional `thm_main` specialization (`thm_main_additiveCosine`), joint non-vacuity and `α = 1 / 2` jump witnesses (`thm_main_additiveCosine_hyps_witness`, `cosineNoiseMeasure_half_entropy_jump`), and subchannel mutual information identity (`subchannel_mutualInfo_eq_negEntropy`).
- `Papers/arxiv_2610_32760/FourierExample.lean`: Section V Fourier trigonometric-polynomial density family (`IsFourierTrigDensity`), closure under circular convolution and Bayes conditioning, recursive subchannel degree bound `≤ 2^n = N` (`fourierTrigDegree_polarSubchannel_bound`), and `Channel`-level additive cosine specialization (`additiveCosineChannel`, `additiveCosineChannel_hasFourierDensities`, `additiveCosine_polarSubchannel_fourierTrigDegree`).
- `Papers/arxiv_2610_32760/HalfCircleLowerBound.lean`: Section V worst-case half-circle source (`halfCircleJoint`), average subchannel entropy `-log 2` (`halfCircleJoint_avg_subchannel_entropy`), unconditional `O(log N)` subchannel negentropy upper bound (`halfCircleJoint_subchannel_negEntropy_le`, `halfCircleJoint_subchannel_negEntropy_le_four_log`), and unconditional `Ω(1 / log N)` slow-polarization lower bound (`halfCircleJoint_unpolarized_fraction_lower_bound`).

Reusable library foundations in `PaperLib/` used and extended by this formalization:

- `PaperLib/MeasureTheory/Group/CompactPollard.lean`: continuous Pollard theorem via Dyson transforms and Kemperman sumset bound on connected compact abelian groups.
- `PaperLib/InformationTheory/Entropy/CompactGroup.lean`: normalized Haar probability measure, normalized Haar differential entropy, conditional Haar differential entropy, convolution monotonicity, and Haar-measure invariance of group shear.
- `PaperLib/InformationTheory/Entropy/CompactGroupJump.lean`: quintic entropy-jump lower bound `gavalakisJumpBound`, `GavalakisEntropyJumpHypothesis`, conditional specializations, and base/sharpness results.
- `PaperLib/InformationTheory/Entropy/SmallEntropyJump.lean`: Hellinger–KL convolution entropy jump for small-divergence densities on compact abelian groups.
- `PaperLib/InformationTheory/Entropy/CircleEntropyJump.lean`: large-divergence convolution entropy jump for symmetric decreasing densities on `AddCircle (1 : ℝ)`.
- `PaperLib/InformationTheory/Entropy/CompactGroupRearrangement.lean`: symmetric decreasing circle rearrangement and Riesz–Sobolev / Rogers–Brascamp–Lieb–Luttinger comparison for circular convolution.
- `PaperLib/InformationTheory/Entropy/ConnectedGroupJump.lean`: unconditional proof of `PaperLib.InformationTheory.gavalakisEntropyJumpHypothesis_of_connected` for all connected, compact, second-countable abelian topological groups.

## Formalization Notes

- In `Papers/arxiv_2610_32760/HalfCircleLowerBound.lean`, the Section V half-circle source is represented on `halfCircleSet = Metric.closedBall (0 : AddCircle (1 : ℝ)) (1 / 4)` (`[-1/4, 1/4] mod 1`), which is translate-equivalent to `[0, 1/2] mod 1` and therefore preserves all Haar differential entropies and polar subchannel entropies. The `O(log N)` subchannel negentropy upper bound (`-h(U_i | U_1^{i-1}, X^N) ≤ log N + log 2 + 1 ≤ 4 log N` for `n > 0`) is proved unconditionally via data processing against all remaining polar coordinates `U_{-i}` and layer-cake integration of the coordinatewise margin bound, yielding `halfCircleJoint_unpolarized_fraction_lower_bound` without requiring an auxiliary lower bound on `-h(U_N | U_1^{N-1})`.
