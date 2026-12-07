# Population-Aware Imitation Learning in Mean-field Games with Common Noise (`arXiv:2605.03357v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, quantitative imitation learning bounds, and
analytical two-state separation example from Grégoire Lambrecht and Mathieu Laurière,
*Population-Aware Imitation Learning in Mean-field Games with Common Noise* (`arXiv:2605.03357v2`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Population-Aware Imitation Learning in Mean-field Games with Common Noise*
- **Author(s)**: Grégoire Lambrecht, Mathieu Laurière
- **Copyright**: Copyright © 2026 Grégoire Lambrecht, Mathieu Laurière (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.03357 (`arXiv:2605.03357v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable compiled mathematical definitions, assumptions, theorems, remarks, and Appendix A
lemmas of `Arxiv_v2.tex` (`arXiv:2605.03357v2`, lines 1–1762 up to
`\end{document}`) are formalized inside `namespace Papers.arxiv_2605_03357` under standard Lean
axioms, with zero `sorry`s and zero external axioms.

- Sections 1, 5, and 6 (`Impact Statement`), together with Subsections 4.1–4.2, 4.5,
  4.7–4.8, and Appendices B–E, contain narrative prose, experimental methodology, empirical Monte
  Carlo / neural-network algorithms, and experimental plots without formal mathematical theorems.
  Subsection 4.6 models the two-state common-noise MFG environment
  analytically using compact noise space `[1/5, 4/5]` and the symmetric 4-atom law `twoStateNu0`
  (in place of the empirical continuous `Beta(α, α)` law on `[0, 1]`) to prove an exact
  population-aware Nash equilibrium, strict vanilla-policy exploitability separation, and joint
  non-vacuity of the main bounds.
- Formalization notes for minor Appendix A indexing details in `Arxiv_v2.tex` (where every stated
  lemma holds as written):
  - In the proof of Lemma A.4 (`Arxiv_v2.tex:1153`), the intermediate geometric sum is shifted by $1$
    (at step $0$, $\rho^A_0 = \rho^E_0 = \rho_0$, so the step-$n$ bound is
    $\delta^{\mathrm{BC}} ((1 + L_E + L_P)^n - 1)/(L_E + L_P)$ as proved in
    `integral_popMeanField_sub_le_bc`), and the stated horizon bound `lemma_A4_bc` holds as written.
  - In the proof of Lemma A.5 (`Arxiv_v2.tex:1210`), the final right-hand side carries index $n$
    instead of $H$, while the lemma statement `\eqref{eq:rhoA1-rhoE1_BC_LP}` (`Arxiv_v2.tex:1168`)
    has $H$ (`lemma_A5_bc`).
  - Lemma A.6 (`\label{lemma:muEA-muEE_ADV_LP}`, `Arxiv_v2.tex:1224`) sums from $n = 1$ to $H - 1$,
    whereas Theorems 3.2 and 3.6 and Lemma A.3 require the full sum from $n = 0$ to $H - 1$;
    `lemma_A6_full` proves the $n = 0, \dots, H - 1$ bound and `lemma_A6` deduces the
    $n = 1, \dots, H - 1$ sum.
  - Theorem 3.1 (`Arxiv_v2.tex:369`) requires $0 < L_P + L_E$ (explicitly noted by the Remark at
    `Arxiv_v2.tex:391-393`; the $L_P = L_E = 0$ case is additionally handled by
    `exploitability_bc_zero_lipschitz`).

## Module Map

| Module | Source section(s) | Key declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_03357/Defs.lean`](Papers/arxiv_2605_03357/Defs.lean) | Sec. 2.1 (`Arxiv_v2.tex:218-266`) | `CommonNoiseMFG`, `Strategy`, `Policy`, `noiseMeasure`, `meanFieldOp`, `meanFieldStep`, `popMeanField`, `agentMeanField`, `stateActionLaw`, `popStateActionLaw`, `value`, `bestResponses`, `IsNashEquilibrium` |
| [`Papers/arxiv_2605_03357/Divergences.lean`](Papers/arxiv_2605_03357/Divergences.lean) | Sec. 2.2 (`Arxiv_v2.tex:268-350`) | `bcDivergenceStep`, `bcDivergence`, `advDivergenceStep`, `advDivergence`, `IsMeanFieldLipschitzMFG`, `IsRewardBounded`, `IsMeanFieldLipschitzPolicy`, `exploitability`, `IsEpsNashEquilibrium` |
| [`Papers/arxiv_2605_03357/Inequalities.lean`](Papers/arxiv_2605_03357/Inequalities.lean) | Appx. A (`Arxiv_v2.tex:878-1246`) | `lemma_A1`, `abs_value_sub_expert_le_stateActionLaw`, `lemma_A2_rho`, `lemma_A2_mu`, `lemma_A3_raw`, `lemma_A3_lipschitz`, `lemma_A4_bc`, `lemma_A4_bc_zero`, `lemma_A4_adv`, `lemma_A5_bc`, `lemma_A5_bc_zero`, `lemma_A5_adv`, `lemma_A6_full`, `lemma_A6` |
| [`Papers/arxiv_2605_03357/ImitationBounds.lean`](Papers/arxiv_2605_03357/ImitationBounds.lean) | Sec. 3, Sec. 4.3–4.4 (`Arxiv_v2.tex:356-559`) | `theorem_BC_exploitability`, `theorem_ADV_exploitability`, `exploitability_bc_populationIndependent`, `exploitability_adv_populationIndependent`, `exploitability_bc_zero_lipschitz`, `exploitability_adv_zero_lipschitz`, `theorem_BC_value_gap`, `theorem_ADV_value_gap`, `relRewardGap`, `relExploitability`, `IsPopulationUnawarePolicy`, `aggregateMeanField`, `aggregateValue`, `aggregateBestResponses` |
| [`Papers/arxiv_2605_03357/Examples.lean`](Papers/arxiv_2605_03357/Examples.lean) | Sec. 4.6 (`Arxiv_v2.tex:597-660`) | `TwoStateNoise`, `twoStatePerturb`, `twoStateNu0`, `twoStateMFG`, `isRewardBounded_twoStateMFG`, `twoStateExpertPolicy`, `isNashEquilibrium_twoStateExpert`, `twoState_vanilla_pos_exploitability`, `twoState_joint_nonvacuity` |
