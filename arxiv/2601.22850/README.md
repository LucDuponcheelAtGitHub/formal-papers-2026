# Convergence Rates for the Alternating Minimization Algorithm in Structured Nonsmooth and Nonconvex Optimization

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2601.22850v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Glaydston C. Bento, Boris S. Mordukhovich, Tiago S. Mota, and Antoine Soubeyran, *Convergence Rates for the Alternating Minimization Algorithm in Structured Nonsmooth and Nonconvex Optimization*, `arXiv:2601.22850v1` (`ProximalAlternating30January2026.tex`).

### 1. Example 3.7 (`\label{exa5}`, `ProximalAlternating30January2026.tex`, lines 310–335)

#### Source statement (`arXiv:2601.22850v1`)

In Example 3.7, the authors consider the bifunction

$$
L(x, y) = |x| + |y| + |x - y|^2, \qquad (x, y) \in \mathbb{R}^2,
$$

at the critical point $(\bar x, \bar y) = (0, 0)$. For $x \ne 0$ and $y \ne 0$, lines 321–333 derive

$$
\|\nabla L(x, y)\|^2 = 2 + 8(x - y)^2 + 4(x - y)\big(\mathrm{sign}(x) - \mathrm{sign}(y)\big) \ge c > 0
$$

near the origin, and deduce that for every $q \in [0, 1)$ there exist a neighborhood $U$ of $(0, 0)$ and a constant $M > 0$ such that

$$
\|\nabla L(x, y)\| \ge c \ge M\big(|x| + |y| + (x - y)^2\big)^q \quad \text{whenever } (x, y) \in U,
$$

followed on line 334 by the concluding clause *"which indicates the violation of the exponent PLK condition."*

#### Mathematical observation

Under Definition 2.2 (`\label{def:kl}`, `\eqref{desigualdadeklND}`, and `\eqref{pl}`), the exponent PLK condition at $(\bar x, \bar y) = (0, 0)$ with $\varphi(t) = M_0 t^{1 - q}$ ($M_0 > 0$, $q \in [0, 1)$) requires

$$
\mathrm{dist}\big(0, \partial_M L(x, y)\big) \ge b \big(L(x, y) - L(0, 0)\big)^q, \qquad b := \frac{1}{M_0 (1 - q)} > 0,
$$

for all $(x, y) \in U$ with $0 < L(x, y) - L(0, 0) < \eta$. Consequently, a uniform positive lower bound on subgradient norms near $(0, 0)$ **implies satisfaction**, rather than violation, of the exponent PLK condition for every $q \in [0, 1)$:

1. Away from both coordinate axes on $B\big((0, 0), \tfrac{1}{16}\big)$, $\|\nabla L(x, y)\| \ge 1 \ge \big(|x| + |y| + (x - y)^2\big)^q$ holds for every $q \in [0, 1)$ (`Papers.arxiv_2601_22850.example5_displayed_bound` in `Papers/arxiv_2601_22850/PLKCalculus.lean`).
2. Along the coordinate axes $x = 0$ or $y = 0$ inside $B\big((0, 0), \tfrac{1}{16}\big) \setminus \{(0, 0)\}$, every Mordukhovich limiting subgradient $\xi \in \partial_M L(x, y)$ satisfies $\|\xi\| \ge \tfrac{1}{2}$ because the nonzero coordinate still contributes a unit sign component perturbed by at most $2|x - y| < \tfrac{1}{8}$ (`Papers.arxiv_2601_22850.half_le_norm_of_mem_limitingSubdiff_example5Cost`).
3. Therefore $L(x, y) = |x| + |y| + (x - y)^2$ **satisfies** the exponent PLK condition at $(0, 0)$ (with $0 \in \partial_M L(0, 0)$ and all standing assumptions $(\mathcal{H})$ met via $f(x) = |x|$, $Q(x, y) = (x - y)^2$, $g(y) = |y|$) for **every** exponent $q \in [0, 1)$, including $q = 0$ (`Papers.arxiv_2601_22850.hasExponentPLKAt_example5Cost` in `Papers/arxiv_2601_22850.lean`, `Papers.arxiv_2601_22850.hasSubdiffLojasiewiczAt_example5Cost`, and `Papers.arxiv_2601_22850.exists_satisfiesSubdiffKLOn_example5Cost_zero` in `Papers/arxiv_2601_22850/PLKCalculus.lean`).

#### Repaired contrast with the proximally perturbed form `\eqref{prox}`

By contrast, for the genuine proximally perturbed potential of Theorem 3.3 (`\label{meiobloco}`, `\eqref{prox}`) built from $f(x) = |x|$ (which has exponent PLK at $0$ for every $q \in [0, 1)$) and $\beta = 2$,

$$
F(x, y) = |x| + (x - y)^2,
$$

evaluating along the vertical axis $(0, t)$ ($t > 0$) yields $F(0, t) = t^2$ and $(2t, 2t) \in \partial_M F(0, t)$ of norm $2\sqrt{2}\,t = O(t)$, whereas $F(0, t)^q = t^{2q} \gg t$ whenever $q \in [0, 1/2)$. Hence $F(x, y) = |x| + (x - y)^2$ **violates** the exponent PLK condition at $(0, 0)$ for every $q \in [0, 1/2)$ (`Papers.arxiv_2601_22850.not_hasExponentPLKAt_proxPerturbedCost_abs_lt_half` and `Papers.arxiv_2601_22850.not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half`), confirming that the hypothesis $\alpha \in [1/2, 1)$ in Theorem 3.3 cannot be lowered below $1/2$, while adding $|y|$ in $L(x, y) = |x| + |y| + (x - y)^2$ restores all exponents $q \in [0, 1)$.

## Source & Attribution

- **Title**: *Convergence Rates for the Alternating Minimization Algorithm in Structured Nonsmooth and Nonconvex Optimization*
- **Author(s)**: Glaydston C. Bento, Boris S. Mordukhovich, Tiago S. Mota, Antoine Soubeyran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2601.22850 (`arXiv:2601.22850v1`); arXiv math.OC (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, and illustrative examples of `arXiv:2601.22850v1` (Sections 1–4) under standard Lean axioms, using zero external axiom declarations:

- **Sections 1–2 (`Basic.lean`)**: Structured nonsmooth nonconvex objective $L(x, y) = f(x) + Q(x, y) + g(y)$ on the Euclidean product space `WithLp 2 (E₁ × E₂)`, standing assumptions $(\mathcal{H})$ and $(\mathcal{H}_1)$, proximal alternating minimization dynamics, finite-dimensional iterate existence via Moreau–Yosida resolvents, sufficient decrease, square-summable step lengths, explicit Fréchet and Mordukhovich limiting subgradients at iterates, relative-error subgradient bounds, cluster-point $M$-stationarity, and the basic, exponent ($q \in [0, 1)$), and lower-exponent ($q \in (0, 1/2)$) Polyak–Łojasiewicz–Kurdyka (`PLK`) conditions.
- **Section 3 (`PLKCalculus.lean` and `Papers/arxiv_2601_22850.lean`)**: Minimal PLK exponent predicates (`IsMinimalLojasiewiczExponentAt`, `IsMinimalExponentPLKAt`), scalar consistency of structured objectives with lower PLK exponents ($L(x) = |x|^{3/2} + x^2$ with minimal exponent $1/3$), coordinatewise Fréchet and limiting subdifferentials and the $\max_j \alpha_j$ PLK calculus for block-separable sums on `PiLp 2 E`, PLK exponent transfer for proximally perturbed potentials $F(x, y) = f(x) + \frac{\beta}{2}\|x - y\|^2$ with $\alpha \in [1/2, 1)$, minimality of $\max_j \alpha_j$ at blockwise critical points, non-minimality at noncritical points, lower-exponent coupling phenomenon $L(x, y) = |x|^{3/2} + |y|^{3/2} + (x - y)^2$, and the full subdifferential analysis of $L(x, y) = |x| + |y| + (x - y)^2$ alongside $F(x, y) = |x| + (x - y)^2$ (`\label{exa5}`; see `## Formalization Notes`).
- **Section 4 (`ConvergenceRates.lean`)**: Finite-dimensional global finite-length convergence under basic `PLK`, the power-weighted discrete telescoping estimate, four-regime convergence rates for the objective value sequence $\{L(x_k, y_k)\}$ and iterate sequence $\{(x_k, y_k)\}$ on general complete real Hilbert spaces alongside `EuclideanSpace ℝ (Fin n)` specializations — establishing finite termination at $q = 0$, finite termination or Q-/R-superlinear convergence for lower exponents $q \in (0, 1/2)$, Q-/R-linear convergence at $q = 1/2$, and $O(k^{-1/(2q-1)})$ / $O(k^{-(1-q)/(2q-1)})$ sublinear decay for $q \in (1/2, 1)$ — together with an end-to-end coupled non-quadratic low-exponent superlinear convergence witness (`exists_coupled_lowExponent_superlinear_proximalAM`).
- **Section 5**: Qualitative prose discussion of behavioral science and noncooperative worthwhile-to-move potential games in the literature; contains no formal mathematical definitions, lemmas, or theorems.

## Module Map

| File | Source Sections & Labels | Highlights |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_22850/Basic.lean` | Sections 1–2 | `structuredCost`, `HasStandingAssumptions`, `HasInitialStepAssumptions`, `IsProximalAMSeq`, `exists_isProximalAMSeq`, `proximalAM_sufficient_decrease`, `summable_norm_sub_sq_proximalAM`, `toDual_proximalAMSubgradPair_mem_limitingSubdiff`, `proximalAM_clusterPt_stationarity_and_tendsto_toReal`, `HasBasicPLKAt`, `HasExponentPLKAt`, `HasLowerExponentPLKAt` |
| `Papers/arxiv_2601_22850/PLKCalculus.lean` | Section 3 | `IsMinimalLojasiewiczExponentAt`, `example1_deriv_rpow_one_third_le`, `isMinimalLojasiewiczExponentAt_example1Cost`, `blockSeparableSum`, `hasSubdiffLojasiewiczAt_blockSeparableSum`, `proxPerturbedCost`, `hasSubdiffLojasiewiczAt_proxPerturbedCost`, `isMinimalLojasiewiczExponentAt_blockSeparableSum`, `isMinimalLojasiewiczExponentAt_example2Cost`, `hasSubdiffLojasiewiczAt_example3Cost`, `hasSubdiffLojasiewiczAt_example4Cost`, `hasSubdiffLojasiewiczAt_example5Cost`, `not_hasSubdiffLojasiewiczAt_proxPerturbedCost_abs_lt_half` |
| `Papers/arxiv_2601_22850/ConvergenceRates.lean` | Section 4 | `summable_and_tendsto_proximalAM_of_hasBasicPLKAt`, `sum_sub_div_rpow_le`, `proximalAM_value_convergence_rates`, `proximalAM_iterate_convergence_rates`, `proximalAM_value_convergence_rates_euclidean`, `proximalAM_iterate_convergence_rates_euclidean`, `exists_coupled_lowExponent_superlinear_proximalAM` |
| `Papers/arxiv_2601_22850.lean` | Umbrella & Section 3 `HasExponentPLKAt` bridges | Re-exports all three modules and provides `IsMinimalExponentPLKAt`, `hasExponentPLKAt_blockSeparableSum`, `isMinimalExponentPLKAt_blockSeparableSum`, `hasExponentPLKAt_proxPerturbedCost`, `hasLowerExponentPLKAt_example1Cost`, `isMinimalExponentPLKAt_example2Cost`, `hasExponentPLKAt_example3Cost`, `hasLowerExponentPLKAt_example4Cost`, `hasExponentPLKAt_example5Cost`, `not_hasExponentPLKAt_proxPerturbedCost_abs_lt_half` |
| `## Formalization Notes` | Section 3, Example 3.7 | Documents the concluding-clause discrepancy in Example 3.7 (`arXiv:2601.22850v1`, line 334) and its formal resolution |
