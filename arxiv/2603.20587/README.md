# Neural Collapse in the Orthoplex Regime

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Neural collapse in the orthoplex regime** (`arXiv:2603.20587v1`) inside the namespace `Papers.arxiv_2603_20587`.

## Source & Attribution

- **Title**: *Neural collapse in the orthoplex regime*
- **Author(s)**: James Alcala, Rayna Andreeva, Vladimir A. Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie
- **Copyright**: Copyright © 2026 James Alcala, Rayna Andreeva, Vladimir A. Kobzar, Dustin G. Mixon, Sanghoon Na, Shashank Sule, Yangxinyu Xie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.20587 (`arXiv:2603.20587v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, intermediate lemmas, propositions, theorems, and concrete geometric examples in `nc_submitted_version.tex` (`arXiv:2603.20587v1`):

1. **Softmax codes in the orthoplex regime (Section 2)**: proves Rankin's orthoplex bound $\alpha(X) \ge 0$ for $d + 2 \le n \le 2d$ with equality iff $n \le 2d$, the convex-hull separation lemmas, and the equivalence between softmax codes ($\delta(X) = 1$) and spherical codes ($\alpha(X) = 0$).
2. **Self-duality from lack of rattlers (Section 3)**: proves that softmax codes and spherical codes in the orthoplex regime have no rattlers (via the orthoplex structure theorem decomposing $\alpha(X) = 0$ configurations into a linearly independent block $S_0$ and mutually orthogonal minimally dependent blocks $S_1, \dots, S_l$), establishes self-duality from lack of rattlers for all dimensions $d$, and concludes $h_{k,i} = w_k$ for every hardmax code $(W, H)$ when $d \ge 2$, $d + 2 \le n \le 2d$, and $m \ge 1$.
3. **Low- and high-entropy regimes at positive temperature (Section 4)**: proves strict concavity of $f_{n,\tau}$ for small $\tau$ and strict convexity for large $\tau$, proves that regular simplices minimize each orthogonal block's batch objective $\mathcal{L}_{\tau, c}(X)$, proves that the linearly independent block $S_0$ vanishes for every $\tau > 0$, establishes the exact characterization (with thresholds $\tau_-(n) < \tau_+(n)$ depending only on $n$) that the minimizers of $\mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, W)$ over $\mathrm{SMC}(d, n)$ are precisely the low-entropy softmax codes for small $\tau$ and the high-entropy softmax codes for large $\tau$, and constructs the low-dimensional examples from Figure 2 (the cross-polytope, the triangular bipyramid in $(d, n) = (3, 5)$, and the separation between low- and high-entropy softmax codes in $(d, n) = (4, 6)$).

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Numerical plots (such as the finite-temperature curve comparison for $n = 10$ in Figure 3 of the preprint) are empirical illustrations and are not formalized as theorems; see `## Formalization Notes` below for a sign-convention note on the display of $\mathcal{L}_{\mathrm{HM}}(W, H)$ in Section 1 of `nc_submitted_version.tex`.

## Module Map

- `Papers/arxiv_2603_20587.lean`: root umbrella importing all eight modules below.
- `Papers/arxiv_2603_20587/Defs.lean`: Euclidean spherical configurations (`IsSphericalConfig`), cross-entropy loss (`crossEntropyLoss`, `selfCrossEntropyLoss`), hardmax loss (`hardmaxLoss`, `hardmaxLossLiteral`, `IsHardmaxCode`), softmax separation (`softmaxSep`, `IsSoftmaxCode`, `softmaxCodes`), spherical-code inner product (`sphericalMaxInner`, `IsSphericalCodeMin`), rattler predicates (`IsSoftmaxRattler`, `IsTammesRattler`), low-/high-entropy decompositions (`IsLowEntropySoftmaxCode`, `IsHighEntropySoftmaxCode`), batch objectives (`batchLoss`, `scalarBatchObj`), and continuity/compactness/existence results (`continuous_softmaxSep`, `isCompact_softmaxCodes`, `exists_isSoftmaxCode`, `exists_isSphericalCodeMin`, `exists_selfCrossEntropyLoss_minimizer_on_softmaxCodes`).
- `Papers/arxiv_2603_20587/OrthoplexBound.lean`: Rankin's orthoplex bound (`rankin_orthoplex_bound`), convex-hull separation lemmas (`convex_inter_avoids_zero_imp_softmaxSep_lt_one`, `pos_sphericalMaxInner_imp_softmaxSep_lt_one`), equivalence of softmax and spherical codes (`softmaxSep_le_one`, `softmaxSep_eq_one_iff`, `isSoftmaxCode_iff_isSphericalCodeMin`, `crossPolytope_subset_isSoftmaxCode`), and non-vacuity witnesses (`exists_witness_convex_inter_avoids_zero`, `exists_witness_pos_sphericalMaxInner`, `crossPolytopeCode_isSoftmaxCode_and_isSphericalCodeMin`, `exists_softmaxCode_and_sphericalCodeMin`).
- `Papers/arxiv_2603_20587/OrthoplexStructure.lean`: orthoplex structure theorem (`orthoplex_structure_theorem`), absence of Tammes rattlers (`no_tammes_rattlers`, `isSphericalCodeMin_no_tammes_rattlers`), non-vacuity witness (`exists_orthoplexStructure_witness`), and existence of origin-centered regular simplices in prescribed subspaces (`exists_originRegularSimplex_in_subspace`).
- `Papers/arxiv_2603_20587/SelfDuality.lean`: absence of softmax rattlers (`no_softmax_rattlers`), hardmax-softmax code bridges (`isSoftmaxCode_of_isHardmaxCode`, `exists_hardmaxCode_of_isSoftmaxCode`), self-duality from lack of rattlers (`selfduality_from_lack_of_rattlers`), self-duality of hardmax codes (`hardmaxCode_selfdual`), non-vacuity witnesses (`exists_selfduality_from_lack_of_rattlers_witness`, `exists_hardmaxCode_orthoplex`), and the Section 1 hardmax sign counterexamples (`hardmaxLossLiteral_orthoplex_counterexample`, `not_isHardmaxCodeLiteral_selfdual_orthoplex`).
- `Papers/arxiv_2603_20587/ScalarConvexity.lean`: strict concavity and strict convexity of $f_{n,\tau}$ (`scalarBatchObj_strictConcave_strictConvex`), dimensional consequences for sum minimizers (`strictConcave_sum_minimizer_imp_low_entropy_dims`, `strictConvex_sum_minimizer_imp_high_entropy_dims`), and joint-hypothesis witnesses (`exists_strictConcave_sum_minimizer_witness`, `exists_strictConvex_sum_minimizer_witness`).
- `Papers/arxiv_2603_20587/BatchSimplex.lean`: regular-simplex minimality and equality cases for $\mathcal{L}_{\tau,c}(X)$ (`batchLoss_ge_regularSimplex`, `batchLoss_eq_regularSimplex_iff`, `batchLoss_minimizer_regularSimplex`, `exists_batchLoss_minimizer`, `finsetBatchLoss_eq_scalarBatchObj`).
- `Papers/arxiv_2603_20587/EntropyRegimes.lean`: vanishing of $S_0$ for $\tau > 0$ (`selfCrossEntropyLoss_minimizer_empty_S0`, `exists_selfCrossEntropyLoss_minimizer_witness`) and temperature-regime characterization of minimizers over $\mathrm{SMC}(d, n)$ (`low_high_entropy_regimes`, `low_high_entropy_regimes_iff`, `low_high_entropy_regimes_uniform`).
- `Papers/arxiv_2603_20587/EntropyExamples.lean`: concrete constructions and separation examples (`crossPolytopeCode_low_and_high_entropy`, `exists_triangularBipyramid_low_and_high_entropy`, `exists_dim4_sixPoints_low_vs_high_entropy`).

## Theorem Correspondence

| Source (`nc_submitted_version.tex`) | Lean declaration (`Papers.arxiv_2603_20587`) | Module |
| :--- | :--- | :--- |
| Section 1 hardmax-softmax bridge (Jiang et al. Thm C.7) | `isSoftmaxCode_of_isHardmaxCode`, `exists_hardmaxCode_of_isSoftmaxCode` | `SelfDuality.lean` |
| Section 1 cross-polytope subset softmax codes | `crossPolytope_subset_isSoftmaxCode` | `OrthoplexBound.lean` |
| Proposition 1 (`prop.rankin orthoplex bound`) | `rankin_orthoplex_bound` | `OrthoplexBound.lean` |
| Theorem 2 (`thm.softmax codes in orthoplex regime`) | `softmaxSep_le_one`, `softmaxSep_eq_one_iff`, `isSoftmaxCode_iff_isSphericalCodeMin` | `OrthoplexBound.lean` |
| Lemma 3 (`lem.K avoids 0`) | `convex_inter_avoids_zero_imp_softmaxSep_lt_one` | `OrthoplexBound.lean` |
| Lemma 4 (`lem: acute angle implies short distance`) | `pos_sphericalMaxInner_imp_softmaxSep_lt_one` | `OrthoplexBound.lean` |
| Theorem 5 (`thm.selfduality`) | `hardmaxCode_selfdual` | `SelfDuality.lean` |
| Definition 6 | `IsSoftmaxRattler`, `IsTammesRattler` | `Defs.lean` |
| Proposition 7 (`prop.selfduality from lack of rattlers`) | `selfduality_from_lack_of_rattlers` | `SelfDuality.lean` |
| Lemma 8 (`softmax-norattler`) | `no_softmax_rattlers` | `SelfDuality.lean` |
| Lemma 9 (`lem.no Tammes rattlers`) | `no_tammes_rattlers`, `isSphericalCodeMin_no_tammes_rattlers` | `OrthoplexStructure.lean` |
| Proposition 10 (`prop.orthoplex structure theorem`) | `orthoplex_structure_theorem` | `OrthoplexStructure.lean` |
| Definition 11 | `IsLowEntropySoftmaxCode`, `IsHighEntropySoftmaxCode` | `Defs.lean` |
| Theorem 12 (`thm.low high entropy`) | `low_high_entropy_regimes`, `low_high_entropy_regimes_iff`, `low_high_entropy_regimes_uniform` | `EntropyRegimes.lean` |
| Lemma 13 (`lem.simplex batches`) | `batchLoss_minimizer_regularSimplex` | `BatchSimplex.lean` |
| Lemma 14 (`lem.empty S_0`) | `selfCrossEntropyLoss_minimizer_empty_S0` | `EntropyRegimes.lean` |
| Lemma 15 (`lem.concave-convex`) | `scalarBatchObj_strictConcave_strictConvex` | `ScalarConvexity.lean` |
| Figure 2 (`fig.softmax_codes`) | `crossPolytopeCode_low_and_high_entropy`, `exists_triangularBipyramid_low_and_high_entropy`, `exists_dim4_sixPoints_low_vs_high_entropy` | `EntropyExamples.lean` |

## Formalization Notes

- **Sign convention in the Section 1 hardmax objective** (`nc_submitted_version.tex:133`, `arXiv:2603.20587v1`): In the displayed hardmax optimization problem arising as the $\tau \to 0^+$ limit of $\tau \mathcal{L}_{\mathrm{CE}}^{(\tau)}(W, H)$, the objective is written as
  $$\mathcal{L}_{\mathrm{HM}}(W, H) := \max_{k \in [n]} \max_{i \in [m]} \max_{k' \neq k} \, \langle w_k - w_{k'}, h_{k,i} \rangle.$$
  Minimizing $-\log\!\big(\exp(\langle w_k, h_{k,i}\rangle / \tau) / \sum_j \exp(\langle w_j, h_{k,i}\rangle / \tau)\big)$ corresponds instead to maximizing the margin $\min_{k' \neq k} \langle w_k - w_{k'}, h_{k,i} \rangle$, which is equivalent to minimizing
  $$\max_{k \in [n]} \max_{i \in [m]} \max_{k' \neq k} \, \langle w_{k'} - w_k, h_{k,i} \rangle.$$
  With the printed sign $\langle w_k - w_{k'}, h_{k,i} \rangle$, minimizing favors $h_{k,i} = -w_k$ rather than $h_{k,i} = w_k$, reversing Theorem 5 (`thm.selfduality`) and Proposition 7 (`prop.selfduality from lack of rattlers`).
  - `Papers.arxiv_2603_20587.hardmaxLoss` (`Papers/arxiv_2603_20587/Defs.lean`) adopts the intended sign $\langle w_{k'} - w_k, h_{k,i} \rangle$, under which Theorem 5 (`Papers.arxiv_2603_20587.hardmaxCode_selfdual`) and Proposition 7 (`Papers.arxiv_2603_20587.selfduality_from_lack_of_rattlers`) are proved in full.
  - `Papers.arxiv_2603_20587.hardmaxLossLiteral` (`Papers/arxiv_2603_20587/Defs.lean`) preserves the literal printed expression, `Papers.arxiv_2603_20587.hardmaxLossLiteral_orthoplex_counterexample` proves that on the 2-dimensional cross-polytope ($d = 2, n = 4, m = 1$) we have $\mathcal{L}_{\mathrm{HM}}^{\mathrm{lit}}(W, -W) \le -1 < 2 \le \mathcal{L}_{\mathrm{HM}}^{\mathrm{lit}}(W, W)$, and `Papers.arxiv_2603_20587.not_isHardmaxCodeLiteral_selfdual_orthoplex` (`Papers/arxiv_2603_20587/SelfDuality.lean`) proves under standard Lean axioms that self-duality ($h_{k,i} = w_k$) fails for global minimizers of `hardmaxLossLiteral` in $(d, n, m) = (2, 4, 1)$.
