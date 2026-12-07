# Perturbation is All You Need for Extrapolating Language Models (`arXiv:2605.04344v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algorithms, and theoretical guarantees in Zetai Cen, Jin Zhu, Xinwei Shen, and Chengchun Shi, *Perturbation is All You Need for Extrapolating Language Models*, `arXiv:2605.04344v2` (`main_v3_arxiv.tex`). All sound definitions, upstream lemmas, independent results, repaired minor discrepancies, and disproofs are formalized without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); the final `AssumpUI` claim of Proposition 2 (`prop: extrap_synonym`, `main_v3_arxiv.tex:921–922`) is refuted in [`Papers.arxiv_2605_04344.disproof_prop_extrap_synonym_assumpUI`](Papers/arxiv_2605_04344/CounterexamplesAndWitnesses.lean).

## Source & Attribution

- **Title**: *Perturbation is All You Need for Extrapolating Language Models*
- **Author(s)**: Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun Shi
- **Copyright**: Copyright © 2026 Zetai Cen, Jin Zhu, Xinwei Shen, Chengchun Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.04344 (`arXiv:2605.04344v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

1. **Proposition 2 (`prop: extrap_synonym`, `main_v3_arxiv.tex:911–923, 2384–2434`, `arXiv:2605.04344v2`)**:
   - **Partial-sequence replacement (`1 ≤ ℓ < L`)**: When replacing only the last `ℓ < L` tokens, sequences differing in the untouched prefix `0 ..< L - ℓ` have disjoint perturbed laws (`tvMetric = 1`), so both $\alpha(T) \le \min((1-\beta)\ell, 1)$ and $\mathcal{U}_{\mathcal{P}^{\textnormal{perturb}}}(\delta) \le 2 \min((1-\beta)\delta, 1)$ fail without prefix agreement (`Papers.arxiv_2605_04344.counterexample_prop2_partial_ell` at `L = 2`, `ℓ = 1`, `β = 3 / 4`, `𝒳 = {toHamming ![0, 0]}`, `δ = 1`). We formalize the sharp bounds under full-sequence replacement `ℓ = L` (`dobrushinCoeff_tokenReplaceKernel_full_le`, `etaT_tokenReplaceKernel_full_le`, `prop_extrap_synonym_full`) and for arbitrary `ℓ` under prefix agreement (`etaT_tokenReplaceKernel_le_of_prefix`, `prop_extrap_synonym_of_prefix`), while retaining `synonymKernel` and `prop_extrap_synonym` from the prior model.
   - **Final `AssumpUI` claim (`main_v3_arxiv.tex:921–922`, proof at `2429–2433`)**: The claim *"if $Q_0$ has support outside of $\mathcal{X}$, then the corresponding class $\mathcal{P}^{\textnormal{perturb}}$ satisfies Assumption 1"* (`ass: UI`) is refuted formally by `Papers.arxiv_2605_04344.disproof_prop_extrap_synonym_assumpUI` ([`CounterexamplesAndWitnesses.lean`](Papers/arxiv_2605_04344/CounterexamplesAndWitnesses.lean)) for every sequence length `L ≥ 1`, suffix perturbation span `1 ≤ ℓ ≤ L`, and replacement rate `β ∈ (0, 1)`, using a vocabulary distribution `Q₀` supported solely outside `𝒳` (`tokenReplaceKernel L ℓ β Q₀ x 𝒳ᶜ > 0` for every `x ∈ 𝒳`) and distinct Markov base kernels `P 0 ≠ P 1` whose perturbed kernels coincide identically on `𝒳` by cancelling opposite differences on `𝒳` and `𝒳ᶜ`. Standing-hypothesis non-vacuity is established in `Papers.arxiv_2605_04344.witness_prop_extrap_synonym_standing_hyps` ([`CounterexamplesAndWitnesses.lean`](Papers/arxiv_2605_04344/CounterexamplesAndWitnesses.lean)). All remaining theorems, propositions, lemmas, and corollaries in `arXiv:2605.04344v2` are independent of this `AssumpUI` claim and are formalized.
2. **Theorem S6(i) (`thm: extrap_perturb`, `main_v3_arxiv.tex:1686`) and Lipschitz TV remark (`main_v3_arxiv.tex:1817`, `arXiv:2605.04344v2`)**: While Theorem 3 (`thm: just_perturb`, `main_v3_arxiv.tex:847`) and the Appendix proof (`main_v3_arxiv.tex:2116–2136`) in `v2` include the factor of `2`, the statement of Theorem S6(i) and the Lipschitz remark still write $\eta_T(\delta)$ and $L\delta$ without the factor of `2`. Applying the triangle inequality across two perturbed models requires `2 * etaT T 𝒳 δ` and `2 * L * δ`, and both factors of `2` are sharp (`Papers.arxiv_2605_04344.counterexample_thm4_i_factor` and `Papers.arxiv_2605_04344.counterexample_lipschitz_tv_factor`). Formalized with the sharp factor of `2` in `thm_extrap_perturb_part_i` and `extrapUncertainty_le_two_mul_lipschitz`.
3. **Assumption S3 (`ass: SP`, `main_v3_arxiv.tex:1639–1643`, `arXiv:2605.04344v2`)**: Reading *"there exists some perturbation process in each $P_\theta \in \mathcal{P}$ such that $T_\beta(\cdot|\bm{X}') = T_\beta(\cdot|\bm{X}_0)$ for some $\bm{X}_0 \in \mathcal{X}$"* with `x₀` permitted to depend on `θ` (`AssumpSPLiteral`) does not imply extrapolability (`Papers.arxiv_2605_04344.counterexample_thm6_assumpSPLiteral`). Formalized in `thm_extrap_class_charac` using the shared-witness condition `AssumpSPShared` (`∃ x₀ ∈ 𝒳, ∀ θ, T θ x' = T θ x₀`).
4. **Theorem S9 (`thm: extrap_RKHS`, `main_v3_arxiv.tex:1847–1867, 2322–2338`, `arXiv:2605.04344v2`)**: The Fubini step in the proof exchanges $\int \mathrm{d}T(\widetilde{\bm{X}}|\bm{X})$ and $\int f_j(i)\,\mathrm{d}P_\theta(i|\widetilde{\bm{X}})$, which requires integrability of `f j` with respect to the composite measure `perturbedKernel P T θ x` rather than solely under each `P θ y` (`Papers.arxiv_2605_04344.counterexample_thm7_unbounded_fubini`). Formalized with the explicit composite-integrability hypothesis `hf_int` in `thm_extrap_RKHS` and `thm_extrap_RKHS_general`, and discharged automatically without `hf_int` for bounded measurable `f j` in `thm_extrap_RKHS_of_bounded` and `thm_extrap_RKHS_general_of_bounded`.
5. **Proposition S3 (`prop: propF1_engression`, `main_v3_arxiv.tex:1874–1884, 2440–2443`, `arXiv:2605.04344v2`)**: The theorem statement is true and formalized in `prop_propF1_engression`, whereas the proof's intermediate substitution $g_\theta(x+\eta)+\beta x+\xi = g_\gamma(x+\eta)+\xi$ omits the cross term $\beta\eta$ (`Papers.arxiv_2605_04344.counterexample_prop2_proof_identity`). The formal proof verifies identifiability of `(\theta_0, \theta_1 + \beta, \theta_2)` directly from the second-moment expansion of `g_\theta(x+\eta)+\beta x+\xi` using `η`-symmetry.
6. **Non-deductive experimental scope**: Empirical simulation studies and LLM benchmark evaluations (Sections 4–5, Appendix S1.2, and Appendix S3, including empirical plots and tables) are experimental reports outside deductive formalization scope.

## Theorem Coverage

| Source Item (`main_v3_arxiv.tex`) | Lean 4 Declaration(s) | Module |
| --- | --- | --- |
| Eq. (2.1)–(2.3), Autoregressive factorization | `autoregMeasure`, `autoregMeasure_apply_singleton`, `perturbed_logLik_ge_expected_log` | `AutoregressiveModel.lean` |
| Algorithms 1–2 (`alg: pretrain`, `alg: inference`) | `algPretrainLog`, `IsAlgPretrainLogMaximizer`, `algPretrainScore`, `algInferenceKernel` | `AutoregressiveModel.lean` |
| Appendix S1.1, Scoring rules (`eqn: loss_score_population`, `eqn: obj_brier`) | `scoreObjective`, `brierObjective`, `powerScore_unique_maximizer`, `kernel_eq_of_powerScore_maximizer` | `AutoregressiveModel.lean` |
| Definition 1 (`def: dist_extrap`) | `tvMetric`, `supportDist`, `extrapUncertainty`, `IsExtrapolable`, `isExtrapolable_iff_forall_nonneg` | `Defs.lean`, `CoreTheorems.lean` |
| Proposition 1 (`prop: basic_extrap`) | `prop_basic_extrap`, `prop_basic_extrap_part_i`..`iv`, `globalExtrapUncertainty` | `Defs.lean`, `CoreTheorems.lean` |
| Assumption 1 (`ass: UI`) | `AssumpUI`, `assumpUI_iff` | `Defs.lean` |
| Theorem 1 (`thm: simple_extrap_feature_map`) | `thm_simple_extrap_feature_map` | `CoreTheorems.lean` |
| Theorem 2 (`thm: contraction_global_extrap`) | `thm_contraction_global_extrap`, `dobrushinCoeff_le_of_forall` | `CoreTheorems.lean` |
| Theorem 3 (`thm: just_perturb`) | `robustnessConst`, `thm_just_perturb`, `thm_just_perturb_le` | `CoreTheorems.lean` |
| Assumption 2 (`ass: SP_perturb`) | `AssumpSPPerturb`, `assumpSPPerturb_iff` | `Defs.lean` |
| Theorem 4 (`thm: extrap_class_charac_perturb`) | `thm_extrap_class_charac_perturb`, `extrapolable_perturbedClass_of_partition` | `CoreTheorems.lean` |
| Corollary 5 (`coro:dr`) | `coro_dr` | `CoreTheorems.lean` |
| Proposition 2 (`prop: extrap_synonym`) | `tokenReplaceKernel`, `dobrushinCoeff_tokenReplaceKernel_full_le`, `etaT_tokenReplaceKernel_full_le`, `prop_extrap_synonym_full`, `prop_extrap_synonym_of_prefix`; `counterexample_prop2_partial_ell`; disproof `disproof_prop_extrap_synonym_assumpUI` | `SynonymAndEngression.lean`, `CounterexamplesAndWitnesses.lean` |
| Remarks (relaxed support, general divergence) | `rem_relaxed_support_extrap`, `rem_gen_extrap_of_assumpSP`, `rem_gen_extrap_of_assumpSPPerturb`, `rem_gen_extrap_of_assumpUI` | `CoreTheorems.lean` |
| Lemma S1 (`lemma: perturbation_inference`) | `lemma_perturbation_inference` | `CoreTheorems.lean` |
| Lemma S2 (`lemma: UI_imply_zero_cost`) | `lemma_ui_imply_zero_cost`, `perturbationCost_eq_zero_of_assumpUI` | `CoreTheorems.lean` |
| Lemma S3 (`lemma: identify_under_shift`) | `lemma_identify_under_shift_of_nonneg`, `lemma_identify_under_shift` | `SynonymAndEngression.lean` |
| Assumptions S3–S4 (`ass: SP`, `ass: zero_SCE`) | `AssumpSPShared`, `AssumpSPLiteral`, `AssumpZeroSCE` | `Defs.lean` |
| Theorem S6 (`thm: extrap_perturb`) | `thm_extrap_perturb_part_i` (with factor `2`), `thm_extrap_perturb_part_ii` | `CoreTheorems.lean` |
| Theorem S7 (`thm: extrap_feature_map`) | `thm_extrap_feature_map`, `thm_extrap_feature_map_rightInverse` | `FeatureAndRKHS.lean` |
| Theorem S8 (`thm: extrap_class_charac`) | `thm_extrap_class_charac` | `CoreTheorems.lean` |
| Lipschitz TV Remark (`main_v3_arxiv.tex:1817`) | `etaT_le_of_lipschitz`, `extrapUncertainty_le_two_mul_lipschitz` | `FeatureAndRKHS.lean` |
| Theorem S9 (`thm: extrap_RKHS`) | `rkhsLinearFunctional`, `thm_extrap_RKHS`, `thm_extrap_RKHS_general`, `thm_extrap_RKHS_of_bounded` | `FeatureAndRKHS.lean` |
| Proposition S3 (`prop: propF1_engression`) | `engressKernel`, `prop_propF1_engression` | `SynonymAndEngression.lean` |
| Joint non-vacuity witnesses | `witness_joint_core`, `witness_joint_v2_core`, `witness_joint_feature_map`, `witness_joint_rkhs`, `witness_joint_engression`, `witness_joint_synonym`, `witness_joint_v2_tokenReplace`, `witness_prop_extrap_synonym_standing_hyps` | `CounterexamplesAndWitnesses.lean` |

## Build

```bash
lake build
```
