# Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Eric Yachbes and Eva Tardos, *Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion* ([arXiv:2606.22226v1](https://arxiv.org/abs/2606.22226)).

## Scope

Every definition, lemma, proposition, theorem, and corollary in the compiled source (`main.tex`, `arXiv:2606.22226v1`) is formalized and proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.

## Module Map

- [`Papers/arxiv_2606_22226.lean`](Papers/arxiv_2606_22226/): root umbrella importing all modules below.
- [`Papers/arxiv_2606_22226/Defs.lean`](Papers/arxiv_2606_22226/Defs.lean): bit-string Bayesian persuasion model on `Fin n → Bool`, direct obedient signaling schemes (`IsDirectScheme`, `IsObedientOn`, `IsObedientDirectScheme`), expected utilities (`receiverUtility`, `senderUtility`), optimal values (`senderOptVal`, `receiverMaxVal`) with compact attainment (`exists_isSenderOptimal`, `exists_isReceiverMaxOptimal`), prior coordinate marginals (`bitMarginal`), summary quantities (`expectedOnes`, `senderCoordEnvelope`, `priorReceiverUtility`), and independent product priors (`productPrior`).
- [`Papers/arxiv_2606_22226/UniversalBound.lean`](Papers/arxiv_2606_22226/UniversalBound.lean): basic accounting identities and the universal $3/2$ upper bound on $R_{\max}(\mu) / R_0(\mu)$ (Sections 4.1–4.2).
- [`Papers/arxiv_2606_22226/ProductStability.lean`](Papers/arxiv_2606_22226/ProductStability.lean): exact product-prior characterization, LP-dual Lipschitz stability on $K_\delta$, total-variation stability, and pointwise-domination stability near product priors (Section 4.3).
- [`Papers/arxiv_2606_22226/SixBitLowerBound.lean`](Papers/arxiv_2606_22226/SixBitLowerBound.lean): six-bit prior $\mu^{\mathrm{lb}}$, primal obedient scheme, dual certificate, and $39/31 > 5/4$ lower bound (Section 4.4).

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2606_22226`) | Summary |
|:--- |:--- |:--- |
| Section 3.1 (lines 216–231) | `receiverPayoff`, `senderPayoff` | Coordinate matching payoff $u_R(x, a)$ and $1$-count payoff $u_S(a)$ |
| Section 3.2 (lines 233–263) | `IsDirectScheme`, `obedienceCoeff`, `IsObedientOn`, `IsObedientDirectScheme`, `truthfulScheme` | Bayes-plausible direct schemes and weak coordinate obedience |
| Section 3.3 (lines 265–300) | `receiverUtility`, `senderUtility`, `senderOptVal`, `receiverMaxVal`, `bitMarginal`, `expectedOnes`, `senderCoordEnvelope`, `priorReceiverUtility` | Expected utilities, optimal values $S^*(\mu), R_{\max}(\mu)$, and prior summaries $p_i, P, M, R_0$ |
| Section 4.3 (line 484) | `productPrior` | Independent product prior $\pi_\mu = \bigotimes_{i=1}^n \mathrm{Bernoulli}(p_i(\mu))$ |
| Lemma `lem:prior-utility-identity` (line 306) | `prior_utility_identity` | $R_0(\mu) = n + P(\mu) - M(\mu)$ |
| Lemma `lem:sender-receiver-tradeoff` (line 328) | `sender_receiver_tradeoff` | $R(q) + S(q) \le n + P(\mu)$ for every obedient direct scheme $q$ |
| Lemma `lem:sender-coordinate-upper-bound` (line 347) | `sender_coordinate_upper_bound` | $S^*(\mu) \le M(\mu)$ |
| Lemma `lem:or-scheme-lower-bound` (line 383) | `orScheme`, `or_scheme_lower_bound` | $(M(\mu) + P(\mu)) / 2 \le S^*(\mu)$ via bitwise OR scheme $q^{\mathrm{OR}}$ |
| Theorem `thm:universal-upper-bound` (line 433) | `universal_upper_bound` | $R_{\max}(\mu) \le (n + R_0(\mu)) / 2$ and $R_{\max}(\mu) / R_0(\mu) \le 3 / 2$ |
| Theorem `thm:product-prior-sender-value` (line 488) | `productScheme`, `product_prior_sender_value` | $S^*(\pi_\mu) = M(\mu)$ |
| Lemma `lem:sender-value-deficit` (line 527) | `sender_value_deficit` | $S^*(\mu) \ge M(\mu) - \Delta \implies R_{\max}(\mu) \le R_0(\mu) + \Delta$ |
| Corollary `cor:product-no-receiver-gain` (line 555) | `product_no_receiver_gain` | $R_{\max}(\pi_\mu) = R_0(\pi_\mu)$ |
| Lemma `lem:sender-value-lipschitz` (line 580) | `sender_value_lipschitz` | $\lvert S^*(D) - S^*(E) \rvert \le (n / \delta)\,\mathrm{tvDist}(D, E) = (2n / \delta)\,d_{\mathrm{TV}}(D, E)$ on $K_\delta$ |
| Corollary `cor:tv-stability` (line 630) | `tv_stability` | $R_{\max}(\mu) \le R_0(\mu) + (n / \delta)\,\mathrm{tvDist}(\mu, \pi_\mu) = R_0(\mu) + (2n / \delta)\,d_{\mathrm{TV}}(\mu, \pi_\mu)$ |
| Lemma `lem:mixture-lower-bound` (line 657) | `mixture_lower_bound` | $\mu \ge (1 - \eta)\pi_\mu \implies S^*(\mu) \ge (1 - \eta) M(\mu)$ |
| Corollary `cor:pointwise-domination-stability` (line 694) | `pointwise_domination_stability` | $R_{\max}(\mu) \le R_0(\mu) + \eta M(\mu) \le R_0(\mu) + \eta n$ and $R_{\max}(\mu) / R_0(\mu) \le 1 + 2\eta$ |
| Lemma `lem:six-bit-primal` (line 746) | `sixBitPrior`, `sixBitPrimalScheme`, `six_bit_primal` | Obedient direct scheme for $\mu^{\mathrm{lb}}$ with $S(q) = 5$ and $R(q) = 39/10$ |
| Lemma `lem:six-bit-dual` (line 803) | `six_bit_dual` | Dual LP certificate proving $S^*(\mu^{\mathrm{lb}}) \le 5$ |
| Theorem `thm:six-bit-lower-bound` (line 869) | `six_bit_lower_bound` | $R_0(\mu^{\mathrm{lb}}) = 31/10$, $S^*(\mu^{\mathrm{lb}}) = 5$, $R_{\max}(\mu^{\mathrm{lb}}) = 39/10$, and $R_{\max}(\mu^{\mathrm{lb}}) / R_0(\mu^{\mathrm{lb}}) = 39/31 > 5/4$ |

## Notes on Normalization Conventions

In `Mathlib.MeasureTheory.Measure.TotalVariation.Defs`, `MeasureTheory.tvDist D.toMeasure E.toMeasure` is the total variation of the signed measure $D - E$, which equals the $\ell_1$ distance $\sum_x \lvert D(x) - E(x) \rvert = 2\,d_{\mathrm{TV}}(D, E)$ (proved in `tvDist_toMeasure_eq_pmfL1Dist`). Accordingly, the factor $(2n / \delta)\,d_{\mathrm{TV}}(D, E) = (n / \delta)\,\Vert D - E \Vert_1$ in Lemma `lem:sender-value-lipschitz` and Corollary `cor:tv-stability` is written as `(n / δ) * MeasureTheory.tvDist D.toMeasure E.toMeasure`.

## Formalization Notes

Source: Eric Yachbes and Eva Tardos, *Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion* (`arXiv:2606.22226v1`, `main.tex`).

None.

## Source & Attribution

- **Title**: *Quantifying Theoretical AI Alignment Guarantees: Receiver-Utility Bounds in Bayesian Persuasion*
- **Author(s)**: Eric Yachbes, Eva Tardos
- **Copyright**: Copyright © 2026 Eric Yachbes, Eva Tardos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.22226 (`arXiv:2606.22226v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
