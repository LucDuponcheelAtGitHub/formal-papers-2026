# Weighted Universal Value-at-Risk Superadditivity for Discrete Distributions (`arXiv:2609.26398`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Weighted universal Value-at-Risk Superadditivity for discrete distributions*
- **Author(s)**: Alfred Müller (Department Mathematik, University of Siegen, Germany)
- **Copyright**: Copyright © 2026 Alfred Müller (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26398 (`arXiv:2609.26398v1`); arXiv math.PR (2026-09-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory and umbrella module (`Papers/arxiv_2609_26398.lean`) provide a complete,
unconditional formalization of `arXiv:2609.26398` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms and zero external theorem assumptions.
In particular, Theorem 1 of Chen, Lin, and Wang (2026) on the preservation of weighted universal
Value-at-Risk superadditivity under componentwise monotone convex transformations — cited in the
first step of the proof of Theorem 2.1 — is proved from first principles via right-hand secant
subgradients, alongside explicit constructions of both continuous infinite-mean Cauchy witnesses in
$\mathcal{D}^-$ and the infinite-mean discrete St. Petersburg lottery witness.

## Mathematical Summary

For a real-valued random variable $X : \Omega \to \mathbb{R}$ on a probability space
$(\Omega, \mathcal{A}, P)$ with cumulative distribution function $F_X(t) = P(X \le t)$, the
Value-at-Risk at level $p \in (0, 1)$ is the lower generalized inverse
$$\mathrm{VaR}_p(X) = F_X^{-1}(p) := \inf\{x \in \mathbb{R} : F_X(x) \ge p\}.$$
An $n$-component random vector $(X_1, \dots, X_n)$ satisfies *weighted universal Value-at-Risk
superadditivity* ($\mathrm{WUVS}$) if
$$\mathrm{VaR}_p\!\left(\sum_{i=1}^n \theta_i X_i\right) \ge
  \sum_{i=1}^n \mathrm{VaR}_p(\theta_i X_i)
  \qquad \forall p \in (0, 1),\; \forall (\theta_1, \dots, \theta_n) \in \Delta_n.$$
A distribution function $F_X$ (and by extension $X$) belongs to $\mathcal{D}^-$ if for independent
identically distributed copies $X_1, \dots, X_n$ with distribution function $F_X$ and all
$(\theta_1, \dots, \theta_n) \in \Delta_n$, one has $X_1 \le_{\mathrm{st}} \sum_{i=1}^n \theta_i X_i$
in the usual stochastic order. For multi-component vectors ($n \ge 2$) with independent identically
distributed coordinates, $(X_1, \dots, X_n)$ satisfies $\mathrm{WUVS}$ if and only if
$X_1 \in \mathcal{D}^-$ (whereas at $n = 1$, $\Delta_1 = \{(1)\}$ renders $\mathrm{WUVS}$ trivial
for every random variable).

The paper establishes two main theorems for discrete random variables enumerated by strictly
increasing sequences $\{x_i : i \in I\} \subseteq \mathbb{R}$ over integer subsets
$I \subseteq \mathbb{Z}$ with $P(X = x_i) > 0$ and $\sum_{i \in I} P(X = x_i) = 1$:

1. **Theorem 2.1 (`not_hasWUVS_of_discrete`)**: If $X$ and $Y$ are discrete with enumerations
   $(I, x)$ and $(J, y)$ and indices $i, i + 1 \in I$, $j, j + 1 \in J$ such that
   $P(X = x_{i+1}, Y = y_j) > 0$ and $P(X = x_i, Y = y_{j+1}) > 0$, then $(X, Y)$ does not have
   property $\mathrm{WUVS}$.
2. **Theorem 2.3 (`not_inDMinus_of_discrete_nondegenerate`)**: If $X$ is non-degenerate and
   discrete, then $X \notin \mathcal{D}^-$.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations (`namespace Papers.arxiv_2609_26398`) |
|:--- |:--- |:--- |
| Section 1, subscalability remark (line 140) | `Papers/arxiv-2609.26398/Defs.lean` | `IsSubscalableCdf`, `IsSubscalable` |
| Section 1, Cauchy & convex-Cauchy remarks (line 141) | `Papers/arxiv-2609.26398/DMinus.lean`, `Papers/arxiv-2609.26398/MainResults.lean` | `mem_dMinus_cdf_cauchyMeasure`, `inDMinus_of_hasLaw_cauchyMeasure`, `InDMinus.comp_monotone_convex`, `inDMinus_comp_monotone_convex_cauchyMeasure` |
| Section 1, Definition 1.1 (lines 151–156) | `Papers/arxiv-2609.26398/Defs.lean` | `IsDiscreteEnumeration`, `IsDiscreteRV`, `isDiscreteRV_of_tsum_nat`, `IsNonDegenerate`, `IsDiscreteRV.exists_consecutive_of_nondegenerate` |
| Section 1, CDF, $\mathrm{VaR}_p$, $=_{\mathrm{st}}$, and $\le_{\mathrm{st}}$ (lines 157–170) | `Papers/arxiv-2609.26398/Defs.lean` | `rvValueAtRisk_eq_genInvCdf_sublevelCdf`, `rvValueAtRisk_eq_sInf`, `identDistrib_iff_sublevelCdf_eq`, `StochasticallyLe`, `tfae_stochasticallyLe`, `rvValueAtRisk_comp_monotone_continuous` |
| Section 2, $\Delta_n$, $\mathrm{WUVS}$ (Eq. (1)), $\mathrm{UVS}$, and comonotonicity (lines 178–184, 203) | `Papers/arxiv-2609.26398/Defs.lean`, `Papers/arxiv-2609.26398/WUVS.lean` | `simplex`, `pairWeight`, `uniformWeight`, `HasWUVS`, `HasUVS`, `HasWUVS.hasUVS`, `hasUVS_iff_uniformWeight`, `hasWUVS_comonotone_continuous`, `hasWUVS_self_pair` |
| Section 2, St. Petersburg lottery contrast (line 183) | `Papers/arxiv-2609.26398/MainResults.lean` | `stPetersburgPMF`, `stPetersburgMeasure`, `stPetersburgPayoff`, `not_integrable_stPetersburg`, `hasUVS_stPetersburg_pair`, `not_hasWUVS_stPetersburg_pair`, `not_inDMinus_stPetersburg`, `stPetersburg_summary` |
| Section 2, monotone convex & affine $\mathrm{WUVS}$ invariance (line 191) | `Papers/arxiv-2609.26398/WUVS.lean` | `HasWUVS.comp_monotone_convex`, `HasWUVS.pair_max`, `hasWUVS_pair_pos_affine_iff` |
| Section 2, Theorem 2.1 (lines 186–201) | `Papers/arxiv-2609.26398/WUVS.lean` | `not_hasWUVS_of_discrete`, `not_hasWUVS_vec_of_discrete`, `exists_discrete_pair_not_hasWUVS`, `exists_discrete_pair_hasWUVS` |
| Section 2, Definition 2.2 and Eq. (2) (lines 209–215) | `Papers/arxiv-2609.26398/DMinus.lean` | `dMinus`, `InDMinus`, `mem_dMinus_iff_pi`, `mem_dMinus_iff_forall_iid`, `mem_dMinus_iff_pair`, `inDMinus_const` |
| Section 2, i.i.d. $\mathrm{WUVS} \leftrightarrow \mathcal{D}^-$ equivalence (lines 219–223) | `Papers/arxiv-2609.26398/DMinus.lean`, `Papers/arxiv-2609.26398/MainResults.lean` | `sum_rvValueAtRisk_mul_eq_of_identDistrib`, `hasWUVS_iid_iff_inDMinus`, `hasWUVS_pair_iid_iff_inDMinus` |
| Section 2, Theorem 2.3 (lines 225–231) | `Papers/arxiv-2609.26398/MainResults.lean` | `not_inDMinus_of_discrete_nondegenerate`, `not_mem_dMinus_sublevelCdf_of_discrete_nondegenerate`, `not_hasWUVS_iid_of_discrete_nondegenerate`, `exists_convex_comb_not_stochasticallyLe_of_discrete_nondegenerate` |
