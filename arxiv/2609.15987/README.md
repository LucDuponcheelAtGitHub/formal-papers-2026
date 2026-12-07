# Bellman Policy Optimization (`arXiv:2609.15987v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, derivations, and theorems of
*Bellman Policy Optimization* by Zhuoqing Song, Haotian Xu, Xikun Zhang, and Lidong Bing
(`arXiv:2609.15987v1`).

## Source & Attribution

- **Title**: *Bellman Policy Optimization*
- **Author(s)**: Zhuoqing Song, Haotian Xu, Xikun Zhang, Lidong Bing
- **Copyright**: Copyright © 2026 Zhuoqing Song, Haotian Xu, Xikun Zhang, Lidong Bing (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.15987 (`arXiv:2609.15987v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, identities, and theorems in Sections 2, 3, and Appendix A of
`arXiv:2609.15987v1` are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), inside `namespace Papers.arxiv_2609_15987`, built on canonical
`PMF`, `InformationTheory.klDiv`, `InformationTheory.discreteKLDiv`, `InformationTheory.binaryKL`,
and `InformationTheory.binaryKLDiv` carriers. The empirical training benchmarks and hyperparameter
ablation experiments in Section 4 and Appendices B–C are experimental evaluations rather than
mathematical theorems and are outside the formalization scope.

## Section-to-Module Mapping

| Source section | Lean module | Mathematical content |
|:--- |:--- |:--- |
| Section 2.1 | `Papers.arxiv_2609_15987.Defs` | Token sequence slice helpers, episodic state space $\mathcal{S}$ (`State V`), policy space $\Pi$ (`Policy V := State V → PMF V`) on canonical `PMF`, expectations, policy absolute continuity, and discrete KL divergence `pmfKL` / `pmfKLReal` built on canonical `InformationTheory.klDiv` and `InformationTheory.discreteKLDiv` with Gibbs' inequality. |
| Section 2.1, Section 2.2, Section 2.4, Section 3.1 (residuals) | `Papers.arxiv_2609_15987.Preliminaries` | Episodic termination and valid completion trees, completion probabilities and canonical completion distribution `completionPMF : PMF (List V)` ($\mathbb{P}_\pi(\cdot \mid s_t)$), reachable states $\mathcal{S}_x^\mu$, policy objective $\mathcal{J}(\pi)$, Bellman value/action-value/advantage functions ($V^\pi, Q^\pi, A^\pi$), Bellman expectation equation, zero expected advantage, trajectory advantage telescoping, and token/trajectory PMD residuals ($d_\pi, \delta$). |
| Section 2.3, Section 2.6, Section 3.0, Appendix A.2 | `Papers.arxiv_2609_15987.GRPOAndBinaryKL` | Group reward mean/variance/standard deviation and GRPO normalized advantages $\hat{A}^i$, token-level importance ratio $r_t^i$, clipped GRPO objective and surrogate log-loss with complete five-regime Fréchet and scalar derivative equivalence, BPO smoothed mismatch-correction weight $\omega_t^i$, clipping mask $M_t^i$, BPO per-token loss, and the Appendix A.2 proof of the binary KL gradient identity directly on canonical `InformationTheory.binaryKLDiv`. |
| Section 2.5, Section 3.1, Appendix A.1 | `Papers.arxiv_2609_15987.CriticFreePMD` | Unrestricted `EReal`-valued Policy Mirror Descent and unique optimality of the Gibbs update $\pi^+_{\mu, f}$ over all $p \in \Delta(\mathcal{V})$, advantage-based PMD and invariance under replacing $Q^\mu$ by $A^\mu$, log-partition and reverse-KL optimality identities, `ℝ≥0∞`-valued critic-free squared-residual objective $\mathcal{L}(\pi)$, derivation of reverse absolute continuity on reachable states from $\mathcal{L}(\pi) < \infty$, stopped martingale residual process $(D_t, M_n)$ with $\mathbb{E}[D_t \mid \mathcal{F}_{t-1}] = 0$ and $\mathbb{E}[M_{T_{\max}} \mid \mathcal{F}_n] = M_n$, equivalence theorem (`thm:delta2`) over all $\pi \in \Pi_\mu$ establishing uniqueness on reachable states $\mathcal{S}_x^\mu$ and equality of canonical completion distributions $\mathbb{P}_\pi(\cdot \mid x) = \mathbb{P}_{\pi^+}(\cdot \mid x)$, and a non-degenerate intended-domain and infinity-penalty witness. |
| Section 2.6, Section 3.2 | `Papers.arxiv_2609_15987.PracticalBPO` | Policy-level binary KL divergence $D_{\mathrm{KL}}^{\mathrm{bin}}(\pi(\cdot \mid s) \,\Vert\, \mu(\cdot \mid s); y)$ via canonical `InformationTheory.binaryKL` with unconditional data-processing inequality $D_{\mathrm{KL}}^{\mathrm{bin}} \le D_{\mathrm{KL}}$, trajectory-indexed GRPO and BPO per-token losses, and the four-step practical approximation: Step 1 Fréchet gradient decomposition of the response squared-residual loss, Step 2 unbiased group-mean reward estimation and population inverse-standard-deviation prompt weight $\phi(x) = 1/\sqrt{\mathrm{Var}(R(x, y))}$, Step 3 policy-level binary KL gradient identity on `policyBinaryKL`, and Step 4 masked and clipped BPO loss gradient. |
