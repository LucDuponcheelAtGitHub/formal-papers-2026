# Markov Chain Monte Carlo for Predictively Oriented Posteriors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yann McLatchie, Louis Sharrock, David T. Frazier, and Jeremias Knoblauch,
*"Markov chain Monte Carlo for predictively oriented posteriors"* (`arXiv:2610.01818v1`).

## Source & Attribution

- **Title**: *Markov chain Monte Carlo for predictively oriented posteriors*
- **Author(s)**: Yann McLatchie, Louis Sharrock, David T. Frazier, Jeremias Knoblauch
- **Copyright**: Copyright © 2026 Yann McLatchie, Louis Sharrock, David T. Frazier, Jeremias Knoblauch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.01818 (`arXiv:2610.01818v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Formalized Version**: `arXiv:2610.01818v1` (`mcmc-pro-v3.tex`, compiled text through `\end{document}`).
- **Verification**: Every theorem, lemma, proposition, and corollary is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external literature axioms.
- **Scope**: Formalizes all theoretical definitions, standing assumptions (`ass:convex`, `ass:non-trivial-misspecification-exact`, `ass:entropy`, `ass:concentration_existence`, `ass:log_score`, `ass:concentration`, `ass:poc`, `ass:prior-coercivity`), lemmas (`lem:beta-nonnegative`, `lemma:kl-closeness`, `prop:entropy-curvature`, `lemma:bound`, `lemma:exchangeable-marginals`, `lemma:log-score-beta`, `lemma:di-beta`, `prop:particle-free-energy-decomposition`, `lemma:existence-uniqueness-full-pro`), propositions (`prop:replica-gibbs`, `prop:poc-reference-route`), theorems (`thm:predictive-concentration`, `thm:predictive-concentration-kl`, `thm:posterior-concentration`), `Corollary 1`, Gaussian / exponential-family conjugate updates (`§6.2`, `§B.6`), the Gaussian scale non-existence counterexample (`§C.2`), and the Holley–Stroock LSI criterion (`§D.2`). Empirical numerical experiments in Section 7 and Appendix E are simulation benchmarks and are not formalized.

## Module Overview

- [`Papers/arxiv_2610_01818.lean`](Papers/arxiv_2610_01818/): Root export module re-exporting all ten leaf modules.
- [`Defs.lean`](Papers/arxiv_2610_01818/Defs.lean): Empirical particle measures $\widehat{Q}_m$, predictive distributions $P_Q = P \circₘ Q$, scoring rules $S_n$, divergences $d_{\mathcal{S}}$, ideal and finite-particle PrO objectives, finite-particle Gibbs measure $Q_{n,m}$, common marginal $\overline{Q}_{n,m}$, finite-particle bias $\beta_{n,m}$, Bregman divergence $\mathcal{B}_n$, and standing regularity assumptions.
- [`FiniteParticleBias.lean`](Papers/arxiv_2610_01818/FiniteParticleBias.lean): Non-negativity of $\beta_{n,m}(Q)$ (`lem:beta-nonnegative`), entropy curvature identity (`prop:entropy-curvature`), variational objective upper bound (`lemma:bound`), and KL / total-variation closeness of $\overline{Q}_{n,m}$ to $Q_n$ (`lemma:kl-closeness`, using Mathlib `tvDist / 2` for probability total variation).
- [`ParticleMarginals.lean`](Papers/arxiv_2610_01818/ParticleMarginals.lean): Exchangeability of $Q_{n,m}$ (`lemma:exchangeable-marginals`), particle free-energy decomposition (`prop:particle-free-energy-decomposition`), and $k$-particle marginal KL and total-variation bounds (`Corollary 1`).
- [`Existence.lean`](Papers/arxiv_2610_01818/Existence.lean): Existence, uniqueness, and implicit Gibbs characterization of the ideal PrO posterior (`lemma:existence-uniqueness-full-pro`), coercive Lebesgue-Gibbs prior sufficiency (`ass:prior-coercivity`), and the Gaussian scale non-existence counterexample with finite-particle existence (`§C.2`).
- [`PropagationOfChaos.lean`](Papers/arxiv_2610_01818/PropagationOfChaos.lean): Propagation-of-chaos reference-measure comparison bound (`prop:poc-reference-route` under `ass:poc`), Holley–Stroock bounded-oscillation LSI criterion (`§D.2`), and Gaussian witness on $\mathbb{R}^d$.
- [`Concentration.lean`](Papers/arxiv_2610_01818/Concentration.lean): Predictive generalisation bound for proper convex scoring rules (`thm:predictive-concentration`), explicit finite-particle bias bound for bounded kernel scoring rules (`lemma:di-beta`), and continuous-domain Gaussian witness on $\mathbb{R}$.
- [`LogScoreBias.lean`](Papers/arxiv_2610_01818/LogScoreBias.lean): Explicit $(18 C_{\log})/m$ finite-particle bias bound for the logarithmic scoring rule (`lemma:log-score-beta` under `ass:log_score`), metric Borel and countable bridges, and continuous-domain Gaussian witness on $\mathbb{R}$.
- [`ReplicaGibbs.lean`](Papers/arxiv_2610_01818/ReplicaGibbs.lean): Replica augmentation marginal equivalence, multinomial count conditionals, and independent component particle updates (`prop:replica-gibbs`), together with conjugate Gaussian (`§6.2`) and exponential-family (`§B.6`) parallel updates.
- [`PosteriorConcentration.lean`](Papers/arxiv_2610_01818/PosteriorConcentration.lean): Finite-$n$ and $1 - o(1)$ asymptotic posterior concentration in probability under local Lipschitz identifiability (`thm:posterior-concentration`, `§B.5`), with non-vacuous witnesses on `Bool` and $\mathbb{R}$.
- [`RenyiConcentration.lean`](Papers/arxiv_2610_01818/RenyiConcentration.lean): Convexity of Rényi $\alpha$-divergence in its first argument, Rényi $\alpha$-divergence predictive concentration for $\alpha \in (0, 1)$ (`thm:predictive-concentration-kl`, `§6.3`, `§A.4`), metric and countable specializations, and the $m = \lceil \sqrt{n} \rceil$ $O(n^{-1/2})$ corollary.
- `## Formalization Notes`: Formalization notes log (`None.`).
