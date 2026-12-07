# The $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of Dimensionality

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Josef Dick** and **Friedrich Pillichshammer**, *"The $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of Dimensionality"* (`arXiv:2610.21717`).

## Source & Attribution

- **Title**: *The $L\log L$-Luxemburg Discrepancy for Nonnegative Weights Suffers from the Curse of Dimensionality*
- **Author(s)**: Josef Dick, Friedrich Pillichshammer
- **Copyright**: Copyright © 2026 Josef Dick, Friedrich Pillichshammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21717v1 (`arXiv:2610.21717v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, lemma, proposition, theorem, corollary, and appendix proof of `arXiv:2610.21717` is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or unproven hypotheses. Note that throughout the source preprint, $\mathbb{N}$ denotes the positive integers $\{1, 2, \ldots\}$ (contrasted with $\mathbb{N}_0$); the formalization makes $1 \le d$ and $1 \le N$ explicit wherever positivity of the dimension or node count is invoked.

Key formalized results include:

1. **Orlicz–Luxemburg preliminaries and $L_p$ / $L_1$ embeddings**: For $\Phi(s) = s \log(1 + s)$ on $[0, \infty)$ (extended evenly to $\mathbb{R}$), unit-modular attainment $\rho_\Phi(f / \|f\|_\Phi) = 1$ for bounded measurable functions not almost everywhere zero on $[0, 1]^d$, the $L_1$ embedding $\|f\|_{L_1} \le \kappa \|f\|_\Phi$ where $\kappa \log(1 + \kappa) = 1$, and the $L_p$ embeddings $\|f\|_\Phi \le C_p \|f\|_{L_p}$ for every $p > 1$.
2. **Initial discrepancy asymptotics**: Under the volume-biased product probability measure $\mathrm{d}\nu_d(\boldsymbol{t}) = 2^d v_d(\boldsymbol{t})\,\mathrm{d}\boldsymbol{t}$ on $[0, 1]^d$, the initial discrepancy satisfies
   $$\mathrm{disc}_\Phi(0, d) = \|v_d\|_\Phi = \left(\log 2 - \frac{1}{2} + o(1)\right) \frac{d}{2^d} \qquad (d \to \infty).$$
3. **Discrepancy–integration duality**: Construction of the associate Orlicz norm $\|\cdot\|_{\Phi, *}$, sharp Orlicz–Hölder inequality with explicit norming functions $g_f$, the anchored Sobolev–Orlicz normed space $\mathcal{F}_d$, and the exact worst-case integration duality
   $$e(Q_{\mathcal{P}, \mathcal{A}}; \mathcal{F}_d) = D_N^\Phi(\overline{\mathcal{P}}, \mathcal{A}), \qquad e(0; \mathcal{F}_d) = \mathrm{disc}_\Phi(0, d).$$
4. **Fractional-moment localization, tensor contraction, and the curse of dimensionality**: Localization of $\mathbb{E}_{\nu_d}[Z^{1/2}]$ on typical-volume boxes, one-dimensional maximization with contraction constant $R = \sqrt{4\sqrt{3} - 6}$, positive-mixture subadditivity, and the main complexity lower bound: for every $\varepsilon \in (0, 1)$, there exist $c_\varepsilon > 0$ and $d_0 \ge 1$ such that for all $d \ge d_0$,
   $$N_{\Phi, \mathrm{qmc}}(\varepsilon, d) \ge N_{\Phi, +}(\varepsilon, d) \ge \frac{c_\varepsilon}{d} \left(\frac{3 + 2\sqrt{3}}{6}\right)^d, \qquad \liminf_{d \to \infty} N_{\Phi, +}(\varepsilon, d)^{1/d} \ge \frac{3 + 2\sqrt{3}}{6} = 1.07735\ldots,$$
   establishing the curse of dimensionality for $L\log L$-Luxemburg discrepancy with nonnegative weights, for equal-weight QMC discrepancy, and for nonnegative-weight linear integration rules in $\mathcal{F}_d$.

## Section-to-Module Mapping

| Source section | Lean module | Main contents |
|:--- |:--- |:--- |
| Sections 1–2, Section 3.1, Appendix (Embeddings) | `Papers/arxiv_2610_21717/Preliminaries.lean` | Unit cube measure, $\Phi(s) = \lvert s\rvert \log(1 + \lvert s\rvert)$, $\|\cdot\|_\Phi$, Lemma 3.1, $\kappa$, Lemma 3.2, Remark 3.3 + Appendix proof, discrepancy definitions |
| Section 3.2 | `Papers/arxiv_2610_21717/InitialDiscrepancy.lean` | Volume-biased measure $\nu_d = \mu^{\otimes d}$, $\alpha_d = 2^d \|v_d\|_\Phi$, moments & MGF of $S_d = -\log v_d$, Proposition 3.4 |
| Section 2 (Remark 2.1), Appendix (Duality) | `Papers/arxiv_2610_21717/Duality.lean` | Convex conjugate $\Phi^*$, associate norm $\|\cdot\|_{\Phi, *}$, Lemma 5.1 (Orlicz–Hölder & norming function), normed space $\mathcal{F}_d$, discrepancy–integration duality |
| Section 2 (Complexity) | `Papers/arxiv_2610_21717/Complexity.lean` | Monte Carlo $L_2$-to-$L\log L$ decay, well-definedness & coboundedness of $N_{\Phi, +}(\varepsilon, d)$ and $N_{\Phi, \mathrm{qmc}}(\varepsilon, d)$, `SuffersCurseOfDimensionality`, integration complexity $N_{\mathrm{int}, +}(\varepsilon, d)$ |
| Section 2 (Theorem 2.2, Corollary 2.3), Section 4 | `Papers/arxiv_2610_21717/FractionalMoment.lean`, `Papers/arxiv_2610_21717/MainTheorem.lean` | Lemmas 4.1–4.4, explicit rule bound, Theorem 2.2, Corollary 2.3, and multi-dimensional non-vacuity benchmarks |
| Paper umbrella | `Papers/arxiv_2610_21717.lean` | Re-exports all paper modules |
