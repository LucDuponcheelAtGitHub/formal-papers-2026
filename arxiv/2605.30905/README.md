# A Unifying View of Anchoring via Operator-Side Tikhonov Regularization (`arXiv:2605.30905v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of every definition, proposition, lemma, and theorem in `arXiv:2605.30905v1`
(`arXiv:2605.30905v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero external megatheorems or conditional conjecture assumptions.

## Formalization Notes

Source inspected: Zihao Chen, *"A Unifying View of Anchoring via Operator-Side Tikhonov
Regularization"*, `arXiv:2605.30905v1` (`arXiv:2605.30905v1`, 2026).

None.

## Source & Attribution

- **Title**: *A Unifying View of Anchoring via Operator-Side Tikhonov Regularization*
- **Author(s)**: Zihao Chen
- **Copyright**: Copyright © 2026 Zihao Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.30905 (`arXiv:2605.30905v1`, `arXiv:2605.30905v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

- **Axiomatic Footprint**: Verified solely under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`). No `megatheorem` pillars or unproved hypotheses are used.
- **Carriers**: Fixed-point results are stated on universe-polymorphic real normed spaces
  `[NormedAddCommGroup X] [NormedSpace ℝ X]` using `LipschitzWith 1`, `ContractingWith`,
  `Function.fixedPoints`, and `Asymptotics.IsBigO`. Monotone-equation results are stated on
  universe-polymorphic real inner product / Hilbert spaces
  `[NormedAddCommGroup H] [InnerProductSpace ℝ H]` (`[CompleteSpace H]` where regularized zeros
  are invoked) using `IsMonotoneOperator`, `IsStronglyMonotoneOperator`, `IsCocoercive`, and
  `MonotoneOperator.IsMaximalMonotone`.
- **Formalization notes**: None (`## Formalization Notes`).

## Module Map

All Lean declarations reside in `namespace Papers.arxiv_2605_30905` and are exported via
`Papers/arxiv_2605_30905.lean`:

| Module | Source Section(s) | Main Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2605_30905/Basic.lean` | §2.1–2.2, §3.1, App. A | Residuals $r_T, r_F$, cocoercivity bridge, Picard/forward/EG/PEG base templates, $T_\delta$, $\mathcal{F}_\delta$, $G_{\eta,\delta}$, Lemma A.1 (`scalar_recurrence_bound`) |
| `Papers/arxiv_2605_30905/RegularizedZero.lean` | §4.1 | Lemma 1 (`existsUnique_regMonotoneOp_eq_zero`), Lemma 2 (`regZero_bounded`), Lemma 3 (`norm_regZero_sub_regZero_le`), scaled zeros `scaledRegZero` |
| `Papers/arxiv_2605_30905/Halpern.lean` | §3.2 | Proposition 1 (`fixedPointResidual_halpernSeq_le`), general harmonic schedule (`fixedPointResidual_halpernSeq_le_of_harmonic`), inner-anchored contraction (`contractingWith_innerAnchoredMap`) |
| `Papers/arxiv_2605_30905/FixedPointExtensions.lean` | App. B.1–B.2 | Proposition B.1 (`episodicHalpern_residual_bound`, `norm_sub_episodicHalpernSeq_le`, `isBigO_episodicHalpernSeq_residual`), Proposition B.2 (`norm_sub_viscosityHalpernSeq_le`) |
| `Papers/arxiv_2605_30905/ForwardStep.lean` | §4.2 | Contraction of $I - G_k$, trajectory bound $\|x_k - x_0\| \le 3R$, Theorem 1 (`operatorResidual_regForwardSeq_le`) |
| `Papers/arxiv_2605_30905/Extragradient.lean` | §4.3 | Lookahead-anchored Reg-EG expansion, Lemma 4 (`norm_extragradientStep_sub_zero_le`), Lemma 5 (`norm_regExtragradientSeq_sub_anchor_le`), Theorem 2 (`operatorResidual_regExtragradientSeq_le`) |
| `Papers/arxiv_2605_30905/PastExtragradientPotential.lean` | §4.4 | Query-point-anchored Reg-PEG expansions, Lemma 6 (`norm_peg_step_sub_zero_sq_le`, `norm_regPastExtragradientSeq_sub_zero_sq_le`), Lemma 8 (`pegPotential_le`), Lemma 9 (`sqrt_norm_sq_add_norm_sq_le`) |
| `Papers/arxiv_2605_30905/PastExtragradient.lean` | §4.4 | Lemma 7 (`norm_regPastExtragradientSeq_sub_anchor_le`), Theorem 3 (`operatorResidual_regPastExtragradientSeq_le`) |
| `Papers/arxiv_2605_30905/SaddleOperator.lean` | §2.1, §4.2 | Bilinear saddle operator $F(u,v) = (v,-u)$ on `WithLp 2 (H × H)`, non-cocoercivity, plain forward-step divergence, infinite-dimensional $\ell^2(\mathbb{N})$ joint bounds |
