# The Privacy Subsidy: Kyle's $\lambda$ under Noise-Perturbed Order-Flow Observation

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yuki Nakamura's preprint *The Privacy Subsidy: Kyle's $\lambda$ under Noise-Perturbed Order-Flow Observation* (`arXiv:2605.15746v5`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using `Mathlib` and `TauCeti` probability and analysis infrastructure.

## Formalization Notes

All formalizable definitions, theorems, propositions, corollaries, remarks, batched-swap reductions, and numerical appendix evaluations in `arXiv:2605.15746v5` were formalized faithfully without statement discrepancies.

## Source & Attribution

- **Title**: *The Privacy Subsidy: Kyle's $\lambda$ under Noise-Perturbed Order-Flow Observation*
- **Author(s)**: Yuki Nakamura
- **Copyright**: Copyright © 2026 Yuki Nakamura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.15746 (`arXiv:2605.15746v5`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal definitions, theorems, propositions, corollaries, mathematical remarks, batched-swap reductions, and numerical appendix evaluations in the compiled `arXiv:2605.15746v5` preprint:

- **Single-period noisy Kyle equilibrium (Sections 3–4)**: independent Gaussian primitives $(v, u, \varepsilon)$, canonical product-space realization, Bayesian-rational pricing $p(\tilde{y}) = \mathbb{E}[v \mid \tilde{y}]$, informed-trader best-response uniqueness, existence and uniqueness of $(\beta^\star, \lambda^\star)$, the $\sigma_\varepsilon = 0$ no-privacy limit, the incompatibility between Bayesian informational efficiency and unconditional zero profit when $\sigma_\varepsilon > 0$, comparative statics, and exact preservation of $\mathbb{E}[p^\star \mid v]$ and $\mathrm{Var}(p^\star \mid v)$.
- **Welfare decomposition and privacy subsidy (Section 5)**: zero-sum per-agent expected P&L ($\pi_I, \pi_N, \pi_M$), exact $|\pi_M|$ formula and break-even fee threshold, low-privacy $O(\sigma_\varepsilon^2)$ and high-privacy linear asymptotics, strict convexity/concavity inflection at $\sigma_\varepsilon^\star = \sqrt{2}\,\sigma_u$, noise-trader benefit ($\partial \pi_N / \partial \sigma_\varepsilon > 0$) and incidence limits, and exact welfare neutrality under a volume-proportional break-even fee rate.
- **Zero-knowledge exchange applications and numerical appendix (Section 6 & Appendix A)**: reduction of Penumbra-style $\tau$-batched swaps to no-privacy Kyle with noise scale $\sigma_u \sqrt{\tau}$ (and $\pi_M = 0$), concrete shielded-AMM product-space witnesses, all rows and inflection bounds of the dimensionless table (Table 1, Figure 1), and all BTC/USDT calibration bounds (Table 2), including break-even failure of a $0.1\%$ fee on $\$1\text{B}$ daily volume when $\sigma_\varepsilon \ge \sigma_u$.

Section 7's continuous-time LVR combination discussion and the non-Kyle descriptions of Suave sealed-bid auctions and Renegade midpoint crossings in Section 6.2 are explicitly speculative/out-of-scope future work in the preprint and are not formalized.

## Module Structure

| Module | Contents | Source Correspondence |
|:--- |:--- |:--- |
| [`Papers/arxiv_2605_15746/Setup.lean`](Papers/arxiv_2605_15746/Setup.lean) | Model primitives, canonical product measure, observables, Gaussian projection, best-response conditional expectation | Sections 3.1–3.2, Eq. (2) (proof of Theorem 1) |
| [`Papers/arxiv_2605_15746/Calculus.lean`](Papers/arxiv_2605_15746/Calculus.lean) | Closed-form functions, derivatives, comparative statics, asymptotics, inflection convexity/concavity, incidence calculus, numerical appendix bounds | Propositions 1–2, Corollary 1, Section 5.4, Appendix A (Figure 1, Tables 1–2) |
| [`Papers/arxiv_2605_15746/Equilibrium.lean`](Papers/arxiv_2605_15746/Equilibrium.lean) | Linear equilibrium predicate and pointwise equivalence, best-response uniqueness, existence/uniqueness theorem, sanity & competitive remarks, price distribution given $v$ | Section 3.3, Theorem 1, Remarks 1–2, Proposition 1 |
| [`Papers/arxiv_2605_15746/Welfare.lean`](Papers/arxiv_2605_15746/Welfare.lean) | Per-agent expected P&L, zero-sum identity, privacy subsidy theorem, canonical-measure bridges, volume-proportional break-even fee neutrality | Lemma 1, Theorem 2, Proposition 2, Corollary 1, Remark 3 |
| [`Papers/arxiv_2605_15746/Applications.lean`](Papers/arxiv_2605_15746/Applications.lean) | Penumbra batched-swap reduction and canonical witness, shielded-AMM and BTC/USDT break-even failure witnesses | Sections 6.1–6.2, Appendix A witnesses |
| [`Papers/arxiv_2605_15746.lean`](Papers/arxiv_2605_15746/) | Root umbrella exporting all submodules | Full paper |
