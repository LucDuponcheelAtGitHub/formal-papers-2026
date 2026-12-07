# Polyak-Type Extragradient Methods for Monotone Root-Finding Problems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Polyak-Type Extragradient Methods for Monotone Root-Finding Problems*
(`arXiv:2609.26581`).

## Formalization Notes

### 1. Missing Exponent in Proposition 4.8 (Stability Bound)

- **Source location**: Section 4.2, Proposition 4.8 (stability bound for `DecPolyakSEG`).
- **Printed statement**: Under samplewise $L$-Lipschitzness and $\mu$-strong monotonicity with
  $F(x_*) = 0$ and the stochastic critical condition for $A \in (0, 1)$, the printed stability
  inequality in Proposition 4.8 writes
  $$
    \sup_{k \ge 0} \|x_k - x_*\|^2
    \le
    \max\left\{
      \|x_0 - x_*\|^2,\;
      \frac{1}{\mu^2 (1 - A)} \max_{1 \le i \le n} \|F_i(x_*)\|
    \right\}.
  $$
- **Note**: The recursion in the proof of Proposition 4.8 yields
  $$
    \|x_{k+1} - x_*\|^2
    \le
    \bigl(1 - (1 - A)\alpha_k \mu\bigr)\|x_k - x_*\|^2
    + (1 - A)\alpha_k \mu \frac{\|F_{\mathcal{S}_k}(x_*)\|^2}{\mu^2 (1 - A)},
  $$
  which carries the **squared** norm $\|F_{\mathcal{S}_k}(x_*)\|^2 \le \max_{1 \le i \le n} \|F_i(x_*)\|^2$.
  Omitting the square on $\max_{1 \le i \le n} \|F_i(x_*)\|$ breaks dimensional homogeneity and makes
  the printed inequality false whenever $\max_{1 \le i \le n} \|F_i(x_*)\|$ is sufficiently large.
- **Formalized counterexample (`Papers/arxiv_2609_26581/Stability.lean`)**:
  Take $E = \mathbb{R}$, $n = 2$, mini-batch size $B = 1$, component operators
  $F_1(x) = x + 10$ and $F_2(x) = x - 10$ (`stabilityErratumF`), unique zero $x_* = 0$ of
  $F(x) = x$, $x_0 = 0$, $A = 1/2$, $c_{-1} = 1$, $c_k = \sqrt{k + 1}$, and
  $\gamma_k = \frac{1}{2\sqrt{k + 1}}$ (`stabilityErratumGamma`). Every standing and local
  hypothesis of `DecPolyakSEG` and Proposition 4.8 holds with $L = 1$ and $\mu = 1$
  (`lipschitzWith_stabilityErratumF`, `isStronglyMonotoneOperator_stabilityErratumF`,
  `finiteSumOp_stabilityErratumF_zero`, `stabilityErratumGamma_step_ratio`,
  `satisfiesCriticalCond_stabilityErratum`). On every sample path $\omega \in \mathrm{MiniBatchPath}\,2\,1$,
  $\|x_1(\omega) - x_*\|^2 = 25$ (`decPolyakSEGIter_stabilityErratum_one_norm_sq`), whereas the
  printed right-hand side evaluates to $\max\{0, 2 \cdot 10\} = 20$
  (`stabilityErratum_printedBound_eq`), yielding $20 < \sup_{k \ge 0} \|x_k(\omega) - x_*\|^2$
  pathwise (`stabilityErratum_printedBound_lt_iSup`) and almost surely under `miniBatchMeasure 2 1`
  (`stabilityErratum_printedBound_fails_ae`).
- **Amended statement (`Papers/arxiv_2609_26581/Stability.lean`)**:
  Replacing $\max_{1 \le i \le n} \|F_i(x_*)\|$ by $\max_{1 \le i \le n} \|F_i(x_*)\|^2$ restores
  the exact bound produced by the proof, formalized pathwise in
  `decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le` and almost surely in
  `decPolyakSEGIter_miniBatch_strongMonotone_stability_ae`, together with the extrapolated-point
  bound (`decPolyakSEG_miniBatch_extrap_norm_sub_le`) and compact closed-ball localization
  (`decPolyakSEG_miniBatch_strongMonotone_localization_ae`).

## Source & Attribution

- **Title**: *Polyak-Type Extragradient Methods for Monotone Root-Finding Problems*
- **Author(s)**: TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou
- **Copyright**: Copyright © 2026 TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26581 (`arXiv:2609.26581v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, lemmas, propositions, theorems, and corollaries in Sections 1–4,
together with the analytical operator examples in Section 5 of `arXiv:2609.26581`, are formalized
and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2609_26581`.

- **Reusable background**: Generalized $(L_0, L_1)$-Lipschitz operator theory, Grönwall increment
  bounds, the normed-space `HolderWith` bridge, and the planar hyperbolic saddle operator
  `MonotoneEquation.sinhSaddleOp` are developed in
  `PaperLib.Optimization.MonotoneEquation.GeneralizedLipschitz` on top of Mathlib and existing
  monotone-operator and half-space-projection libraries.
- **Note**: Proposition 4.8 (Section 4.2) prints $\max_{1 \le i \le n} \|F_i(x_*)\|$ instead of
  $\max_{1 \le i \le n} \|F_i(x_*)\|^2$; see `## Formalization Notes` for the compiling
  counterexample and the repaired sharp statement.
- **Non-formalized empirical plots**: Section 5's empirical numerical simulations (random block
  matrices and the `scikit-learn` diabetes robust least-squares benchmark plots) are not simulated,
  while the paper's analytical test operators (quadratic game, Hölder non-gradient operator on
  `WithLp 2 (E × E)` including $\mathbb{R}^{2000}$, and hyperbolic-sine $(L_0, L_1)$-Lipschitz
  saddle operator) and concrete stochastic witnesses are proved and linked to the convergence
  theorems.

## Module Map

| Module | Source sections / results | Main content |
|:--- |:--- |:--- |
| `Papers.arxiv_2609_26581.StochasticBasic` | Sections 1 & 4 (`PolyakSEG`, `DecPolyakSEG`, Definition 4.1, Lemma 4.2) | Finite-sum and mini-batch operators, canonical i.i.d. mini-batch product probability space and natural filtration, conditional expectation pull-out and martingale-difference orthogonality, `PolyakSEG` / `DecPolyakSEG` iterations, and key critical-condition step-size properties. |
| `Papers.arxiv_2609_26581.PolyakEG` | Sections 2 & 3 (Algorithm 1, Figure 1, Definition 3.1, Lemma 3.2, Proposition 3.3, Remark 3, Theorem 3.4) | One-step upper-bound minimization derivation, half-space projection characterization, critical-condition sufficiency (Lipschitz, Hölder, $(L_0, L_1)$-Lipschitz), unified monotone and strongly monotone convergence theorem, and explicit rates (including $A = 1/3 \implies 1 - \mu / (4L)$). |
| `Papers.arxiv_2609_26581.LineSearch` | Section 3 (Algorithm 2, Propositions 3.3 & 3.5) | Parameter-free backtracking algorithm `PolyakEG-LS` (alternating-toggle and $\lambda_{-1}^1 = 0$ variants), finite termination, uniform total call bounds and parameter ceilings for $L$-Lipschitz and $(L_0, L_1)$-Lipschitz operators, $\mathcal{O}(\log(1/\varepsilon))$ call bounds and $\mathcal{O}(\varepsilon^{-2/\nu})$ complexity for $(L, \nu)$-Hölder operators. |
| `Papers.arxiv_2609_26581.PolyakSEG` | Section 4.1 (Theorem 4.3, Proposition 4.4) | Almost-sure $\mathcal{O}(1/K)$ sampled squared-residual bound and conditional-expectation contraction under heterogeneous sample strong monotonicity, mean-residual and expected linear convergence rates, and the two-component non-interpolation divergence counterexample. |
| `Papers.arxiv_2609_26581.DecPolyakSEG` | Section 4.2 (Assumption 4.5, Theorem 4.6, `DecPolyakSEG-LS`, Corollary 4.7) | Pathwise comparison and weighted telescoping inequalities, finite-range integrability on the mini-batch filtration, $\mathcal{O}(1/\sqrt{K+1})$ expected squared residual convergence of `DecPolyakSEG` without interpolation, backtracking `DecPolyakSEG-LS`, and explicit fixed-schedule and line-search rate corollaries. |
| `Papers.arxiv_2609_26581.Stability` | Section 4.2 (Proposition 4.8) | Repaired sharp almost-sure iterate and extrapolated-point stability bounds under samplewise strong monotonicity, compact closed-ball localization in finite-dimensional Euclidean spaces, and compiling counterexample to the printed unsquared norm bound. |
| `Papers.arxiv_2609_26581.Examples` | Section 5 (analytical test operators) | Analytical operator examples (`quadGameOp`, `holderNonGradOp` proved $(2^{1-\nu}\sqrt{1+\rho^2}, \nu)$-Hölder, monotone, and non-gradient, and `MonotoneEquation.sinhSaddleOp`) plus end-to-end deterministic and stochastic theorem instantiations. |
| `Papers.arxiv_2609_26581` | Root export | Re-exports all seven modules above. |
