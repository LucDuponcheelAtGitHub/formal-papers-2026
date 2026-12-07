# A Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the unified Lyapunov and bounded-staleness convergence analysis for Stochastic Average Gradient (SAG), SAGA, and Incremental Aggregated Gradient (IAG) from Feng Zhu, Robert W. Heath Jr., and Aritra Mitra (`arXiv:2602.05304v2`).

## Source & Attribution

- **Title**: *A Short and Unified Convergence Analysis of the SAG, SAGA, and IAG Algorithms*
- **Author(s)**: Feng Zhu, Robert W. Heath Jr., Aritra Mitra
- **Copyright**: Copyright © 2026 Feng Zhu, Robert W. Heath Jr., Aritra Mitra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.05304 (`arXiv:2602.05304v2`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate lemmas, propositions, and main convergence theorems in `arXiv:2602.05304v2` are formalized and proved unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), including Paulin's pseudo-spectral gap mixing-time bounds and non-reversible Markov chain Bernstein inequality (`PaperLib.Probability.MarkovChain.PseudoSpectralGap` and `PaperLib.Probability.MarkovChain.NonreversibleBernstein`).
- In Section 3.5 and Appendix C (Lemma 3.11, Theorem 3.12, Theorem C.1), both the stationary total-variation mixing condition $d_{\mathrm{mix}}(t_{\mathrm{mix}}) \le 1/4$ (including a specialization directly in terms of `ProbabilityTheory.mixingTime` for primitive stochastic matrices) and the pairwise total-variation mixing condition $\bar{d}(t_{\mathrm{mix}}) \le 1/4$ yield $\gamma_{\mathrm{ps}} \ge 1/(2 t_{\mathrm{mix}})$ and are formalized with the exact constant $88$.
- The bounded-staleness event `GoodStalenessEvent K τ seq` formalizes the finite-horizon window coverage condition of Lemma 3.1 (Bounded Staleness: `τ ≤ k ≤ K - 1`, matching `0 ≤ k ≤ K - 1` for staleness `k - τ_{i,k} ≤ τ`), and `iag_cyclic_sc_convergence` / `iag_cyclic_nonconvex_convergence` instantiate the bounded-delay condition of Section 4 (`k > τ_{i,k} ≥ k - τ` for `k ≥ τ`) for `cyclicSchedule N` with exact period `τ = N`.

## Formalization Notes

None.

## Module & Section Correspondence (`arXiv:2602.05304v2`)

| Paper Section / Result | Source Theorem / Reference | Lean Module & Declarations (`namespace Papers.arxiv_2602_05304`) |
| :--- | :--- | :--- |
| Section 1 & Appendix A: Finite-sum objective & PL inequality | Problem (1), Gradient domination | `Defs.lean`: `compositeObj`, `hasFDerivAt_compositeObj`, `gradient_compositeObj`, `hasLipschitzGrad_compositeObj`, `two_mul_mu_mul_sub_le_norm_gradient_sq` |
| Section 2 & Section 4: SAG, SAGA, IAG updates & unbiasedness | SAG, SAGA, and IAG updates | `Defs.lean`: `hasVisitedBefore`, `lastVisit`, `storedGrad`, `sagGrad`, `sagaGrad`, `iagGrad`, `sagIterate`, `sagaIterate`, `iagIterate`, `sagaGrad_uniform_avg_eq_gradient`, `uniform_avg_sagaGrad_eq_gradient` |
| Section 3.1–3.3 & Section 4: Good staleness event & Lyapunov functional | Good event $\mathcal{G}$, Lyapunov function $V_k$, bounded-delay condition | `Defs.lean`: `GoodStalenessEvent`, `goodStalenessEvent_iff_forall_window`, `staleness_le_of_goodStalenessEvent`, `hasVisitedBefore_of_goodStalenessEvent`, `suboptGap`, `gradError`, `windowEnergy`, `weightedWindowEnergy`, `lyapunovVal` |
| Section 3.2: Approximate descent & gradient error | Lemma 3.2, Lemma 3.3, Corollary 3.4 | `Lyapunov.lean`: `suboptGap_succ_le_of_step`, `suboptGap_sagIterate_succ_le`, `suboptGap_sagaIterate_succ_le`, `norm_gradError_sagGrad_sq_le`, `norm_gradError_sagaGrad_sq_le`, `norm_sagGrad_sq_le`, `norm_sagaGrad_sq_le` |
| Section 3.3–3.4: Shifted-window identities & one-step Lyapunov recursion | Fact 3.5, Fact 3.6, Lemma 3.7, non-convex descent | `Lyapunov.lean`: `weightedWindowEnergy_succ_eq`, `weightedWindowEnergy_le_mul_windowEnergy`, `lyapunovVal_sagIterate_succ_le`, `lyapunovVal_sagaIterate_succ_le`, `suboptGap_sagIterate_le_pow_mul_lyapunovVal`, `suboptGap_sagaIterate_le_pow_mul_lyapunovVal`, `lyapunovVal_sagIterate_nonconvex_succ_le`, `lyapunovVal_sagaIterate_nonconvex_succ_le`, `avg_norm_gradient_sq_sagIterate_le`, `avg_norm_gradient_sq_sagaIterate_le` |
| Section 3.3 & Appendix B: Burn-in phase bounds | Lemma 3.8, Claim B.1, Claim B.2 | `BurnIn.lean`: `minNormRadius`, `norm_sagIterate_le_burnin`, `norm_sagaIterate_le_burnin`, `norm_sagGrad_le_burnin`, `norm_sagaGrad_le_burnin`, `lyapunovVal_sagIterate_tau_le`, `lyapunovVal_sagaIterate_tau_le`, `three_mul_pow_sub_tau_le_six` |
| Section 3.1, 3.3–3.4: Bounded staleness & high-probability convergence (I.I.D.) | Lemma 3.1, Theorem 3.9, Theorem 3.10 | `Convergence.lean`: `prob_goodStalenessEvent_ge_one_sub`, `piUniform_goodStalenessEvent_ge`, `prob_staleness_le_ge_one_sub`, `piUniform_staleness_le_ge`, `sag_sc_convergence_of_goodStalenessEvent`, `saga_sc_convergence_of_goodStalenessEvent`, `sag_sc_high_prob_convergence`, `saga_sc_high_prob_convergence`, `sag_nonconvex_high_prob_convergence`, `saga_nonconvex_high_prob_convergence` |
| Section 3.5 & Appendix C: Markov sampling convergence | Lemma 3.11, Theorem 3.12, Theorem C.1 | `Extensions.lean`: `markov_goodStalenessEvent_ge_one_sub`, `markov_goodStalenessEvent_ge_one_sub_of_pairwiseMixingDist`, `markov_staleness_le_ge_one_sub`, `markov_staleness_le_ge_one_sub_of_pairwiseMixingDist`, `sag_sc_markov_high_prob_convergence`, `saga_sc_markov_high_prob_convergence`, `sag_sc_markov_high_prob_convergence_of_pairwiseMixingDist`, `saga_sc_markov_high_prob_convergence_of_pairwiseMixingDist`, `sag_sc_markov_high_prob_convergence_of_mixingTime`, `saga_sc_markov_high_prob_convergence_of_mixingTime` |
| Section 4: Deterministic IAG linear convergence & non-vacuity witnesses | Theorem 4.1 | `Extensions.lean`: `iag_sc_convergence`, `cyclicSchedule`, `iag_cyclic_sc_convergence`, `iag_nonconvex_convergence`, `iag_cyclic_nonconvex_convergence`, `biasedThreeCycleMarkovLaw`, `quadratic3Comp_iag_cyclic_witness`, `quadratic3Comp_sag_iid_witness`, `quadratic3Comp_saga_markov_witness`, `quadratic3Comp_saga_markov_unconditional_witness`, `quadratic3Comp_saga_markov_mixingTime_unconditional_witness` |
