# A Delsarte Linear Programming Approach to the Erdős--Falconer Distance Problem over Finite Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2606.29965v1` (`arXiv:2606.29965v1`), establishing the Delsarte
linear programming bound $|\Delta_Q(E)| > 1 + \alpha(q - 1)$ whenever $|E| \ge C_\alpha q^{m + 1/3}$
for every nondegenerate quadratic form $Q$ on $\mathbb{F}_q^{2m}$ ($m \ge 1$, odd $q \ge q_\alpha$,
$0 < \alpha < 1/2$), together with uniform linear distance-set growth $|\Delta_Q(E)| \gg q$ across
all odd-order finite fields and the Euclidean case $d(x) = \sum_{i=1}^{2m} x_i^2$.

## Source & Attribution

- **Title**: *A Delsarte Linear Programming Approach to the Erdős--Falconer Distance Problem over Finite Fields*
- **Author(s)**: Tao Zhang
- **Copyright**: Copyright © 2026 Tao Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29965 (`arXiv:2606.29965v1`, version `arXiv:2606.29965v1`, 2026-06-29); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, and proof in `arXiv:2606.29965v1` is
formalized in `namespace Papers.arxiv_2606_29965` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external axioms or conditional conjecture hypotheses.

## Module Map

| Module | Contents & Source Correspondence (`main.tex`) |
|:--- |:--- |
| `Papers/arxiv_2606_29965/Defs.lean` | Odd-order finite field properties, quadratic-form distance sets $\Delta_Q(E)$, Euclidean form $d(x)$, dual form $Q^\perp$, sign $\varepsilon_Q$, Kloosterman kernel/matrix/transform, normalized finite averages $\mathbb{E}_\Omega$, and inner distribution $(a_0, (a_t)_{t \in T})$ (Sections 1--3). |
| `Papers/arxiv_2606_29965/QuadraticGaussSums.lean` | One-dimensional Gauss sums, even-dimensional quadratic form exponential sum evaluation (Lemma 2.1), and dual-form nondegeneracy and sign invariance. |
| `Papers/arxiv_2606_29965/KloostermanMoments.lean` | Kloosterman matrix identities $K\mathbf{1} = \mathbf{1}$ and $K^2 = q^2 I - (q + 1)J$ (Lemma 2.2), cubic Kloosterman correlation bound $(q + 1)^2$ (Lemma 2.3), and first three moments of $K\mu$ (Lemma 2.4). |
| `Papers/arxiv_2606_29965/MinimaxCertificates.lean` | Third-moment level-set inequality (Lemma 2.5), extremal bounds on $K\mu$ for small-support probability vectors (Lemma 2.6), von Neumann minimax certificate lemma (Lemma 2.7), and uniform dual certificates $\mu_-, \mu_+$ (Lemma 2.8). |
| `Papers/arxiv_2606_29965/DelsarteConstraints.lean` | Nonzero dual-level Delsarte linear programming constraints via Fourier positivity on $Q^\perp(z) = s$ (Proposition 3.1) and zero dual-level bound $a_0 \le q^{m-1} + |E|/q$ when $\varepsilon_Q = -1$ (Lemma 3.2). |
| `Papers/arxiv_2606_29965/DistanceBound.lean` | Contrapositive Delsarte LP size bound, Main Theorem (`erdos_falconer_distance_bound`, Theorem 1.1 `\label{mainthm}`), uniform linear growth corollaries (`erdos_falconer_linear_distance_growth`, `erdos_falconer_euclidean_distance_growth`, Corollary 1.2), and dimension-$4$ intended-domain non-vacuity checks. |
