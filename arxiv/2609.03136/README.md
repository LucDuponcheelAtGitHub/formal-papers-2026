# Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amadou Cissé, *Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems* (`arXiv:2609.03136v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero `sorry`s.

## Scope

Every compiled mathematical assumption, definition, lemma, proposition, theorem, and corollary in `sn-article.tex` (`arXiv:2609.03136v1`) is formalized on canonical real and complexified Hilbert space, unbounded self-adjoint operator, `C₀`-semigroup, and Sobolev `W^{1,1}` carriers:

- **Sections 2–4** (`Defs`, `Compatibility`): temporal assumptions (`ass:time`, `ass:strong-degeneracy`), principal operator structure (`ass:A0`), trace obstruction (`lem:trace-obstruction`), operator compatibility principle (`thm:compatibility-principle`), operator factorization theorem (`thm:operator-factorization`), and finite-rank structural obstruction (`cor:finite-rank`).
- **Section 5** (`RegularEvolution`, `Errata`): frozen `C₀`-semigroup generation, common invisible invariant subspaces (`def:common-invisible`), repaired persistence of invisible dynamics (`thm:persistence`) and dynamic obstruction (`cor:dynamic-obstruction`) under reducing invariance (`IsCommonInvisibleReducingSubspace`, with a compiling counterexample to the literal domain-intersection statements in `Errata.lean`), and complexified frozen-family output and input Hautus necessary conditions (`thm:frozen-family-hautus`).
- **Section 6** (`SpectralDecomp`, `StabilityCertificate`): critical–residual spectral decomposition, residual dissipation margin (`lem:uniform-high-frequency-dissipation`), weighted spillover estimates (`lem:weighted-spillover-estimates`), critical common quadratic certificate (`prop:critical-quadratic-certificate`), coupled critical–residual uniform exponential stability certificate (`thm:critical-residual-certificate`), and explicit small-gain criterion (`cor:explicit-small-gain`).
- **Sections 7–8** (`LiftingAndSynthesis`): structural decay of spillover operators (`prop:structural-spillover`, for both finite-rank `-B K₁ C` and compact `Aᵣ`), asymptotic automatic certification (`thm:automatic-certification`), structural finite-to-infinite lifting (`thm:finite-to-infinite-lifting`), constructive compatibility feedback (`prop:compatibility-feedback`), endpoint LMI critical static output feedback design (`prop:critical-sof-design`), and end-to-end constructive synthesis (Subsection 8.3).
- **Section 9** (`Examples`): concrete infinite-dimensional parabolic control witness on `ℓ²(ℕ, ℝ)` with the Section 9.1 temporal coefficients `α(t) = t` and `β(t) = t (1 + (1/5) sin(t / 2))`, open-loop unstable low-frequency modes, compatible singular perturbation, and certified closed-loop uniform exponential stability. Empirical plots and numerical solver benchmark tables in Section 9 (Figures 1–6) are outside the scope of theorem formalization.

See `## Formalization Notes` for the Section 5.1 formalization note on `thm:persistence` and `cor:dynamic-obstruction`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2609_03136.lean` | Public umbrella exporting all paper modules |
| `Papers/arxiv_2609_03136/Defs.lean` | Temporal assumptions, `IsPrincipalOperator`, singular/regular solutions, evolution families, invisible subspaces, frozen operators |
| `Papers/arxiv_2609_03136/SpectralDecomp.lean` | Critical/residual subspaces `X_c`, `X_s`, projections `P_N`, `Q_N`, block operators `G_{cc}`, `G_{cs}`, `G_{sc}`, weights, spillover constants, critical LMI |
| `Papers/arxiv_2609_03136/Compatibility.lean` | `trace_obstruction`, `compatibility_principle`, `compatibilityGain`, `operator_factorization_iff`, `finite_rank_of_compatibility` |
| `Papers/arxiv_2609_03136/RegularEvolution.lean` | Frozen `C₀`-semigroups, repaired `persistence_of_common_invisible_dynamics` & `dynamic_obstruction_of_common_invisible_reducing`, `frozen_family_hautus_necessary_conditions` |
| `Papers/arxiv_2609_03136/StabilityCertificate.lean` | `uniform_high_frequency_dissipation`, `weighted_spillover_estimates`, `critical_quadratic_certificate`, `critical_residual_stability_certificate`, `explicit_small_gain_criterion` |
| `Papers/arxiv_2609_03136/LiftingAndSynthesis.lean` | `structural_spillover_decay`, `automatic_certification`, `finite_to_infinite_lifting`, `compatibility_feedback_construction`, `critical_sof_design`, `constructive_sof_synthesis` |
| `Papers/arxiv_2609_03136/Examples.lean` | Infinite-dimensional joint parabolic control witness on `ℓ²(ℕ, ℝ)` |
| `Papers/arxiv_2609_03136/Errata.lean` | Compiling counterexamples `counterexample_literal_persistence` and `counterexample_literal_dynamic_obstruction` |

A reusable paper-independent spectral bridge (`LinearPMap.hasCompactInverse_of_isPositiveDefinite_of_hasCompactResolvent`, monotone `ℕ`-indexed orthonormal eigenbasis construction, and spectral cutoff coercivity) lives in `PaperLib/Analysis/Spectral/PositiveCompactResolvent.lean`.

## Formalization Notes

Source: Amadou Cissé, *Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems*, `arXiv:2609.03136v1`, `sn-article.tex`.

### 1. Domain-Intersection Invariance vs. Reducing Invariance in Theorem `thm:persistence` and Corollary `cor:dynamic-obstruction`

- **Compiled location**: `sn-article.tex`, Section 5.1 (, lines 1140–1174; , lines 1180–1241; , lines 1245–1280).
- **Issue**: Definition  defines a *common invisible invariant subspace* $\mathcal{V} \subset X$ as a closed subspace satisfying $\mathcal{V} \subset \ker C$, $A_r \mathcal{V} \subset \mathcal{V}$, and only the domain-intersection invariance $A_0(D(A_0) \cap \mathcal{V}) \subset \mathcal{V}$, without requiring $D(A_0) \cap \mathcal{V}$ to be dense in $\mathcal{V}$ or $\mathcal{V}$ to be a reducing/resolvent-invariant subspace of $A_0$ ($P_{\mathcal{V}} A_0 \subset A_0 P_{\mathcal{V}}$). In an infinite-dimensional Hilbert space $X$, any closed finite-dimensional subspace $\mathcal{V} = \operatorname{span}\{v\}$ with $v \notin D(A_0)$ has $D(A_0) \cap \mathcal{V} = \{0\}$, so $A_0(D(A_0) \cap \mathcal{V}) = \{0\} \subset \mathcal{V}$ holds automatically even though $\mathcal{V}$ is not invariant under the semigroups generated by $-d A_0 - A_r$ or $-d A_0 - A_r + B K_1 C$. Consequently, the literal statements of Theorem  (closed-loop invariance of $\mathcal{V}$ and equality $\mathcal{U}_{K_1}(t,s) z_0 = \mathcal{U}_0(t,s) z_0$ for all $z_0 \in \mathcal{V}$) and Corollary  (failure of open-loop uniform exponential decay on $\mathcal{V}$ obstructs closed-loop uniform exponential stabilization) do not hold under  alone.
- **Counterexample** (`Papers/arxiv_2609_03136/Errata.lean`):
  On $X = \ell^2(\mathbb{N}, \mathbb{R})$ with $A_0 = \operatorname{diag}(n+1)_{n \ge 0}$ (`LinearPMap.harmonicMulOp`, satisfying ), $A_r = -\tfrac{3}{2} I$, $d_- = 1$, $d_+ = 2$, $B u = u_0 e_0$, $C z = (z_0 - 2 z_1)$, and $v = ((n+1)^{-1})_{n \ge 0} \in \ell^2(\mathbb{N}, \mathbb{R}) \setminus D(A_0)$, the closed nontrivial subspace $\mathcal{V} = \operatorname{span}\{v\}$ satisfies all four conditions of  (`isCommonInvisibleSubspace_errata`). Yet:
  1. At $d_0 = 1 \in [1, 2]$, the frozen open-loop semigroup satisfies $\langle S_{\mathrm{ol}}(t) v, e_0 \rangle = e^{t/2}$ and therefore grows exponentially without bound on $v \in \mathcal{V}$ (`errataOpenLoop_not_exp_decay`), while neither $S_{\mathrm{ol}}(1) v$ nor $S_{\mathrm{cl}}(1) v$ remains in $\mathcal{V}$ and $S_{\mathrm{cl}}(1) v \neq S_{\mathrm{ol}}(1) v$ (`counterexample_literal_persistence`).
  2. With $K_1 = -2$, the closed-loop operator is block-decoupled at $N = 2$ with critical Lyapunov weight $P = \operatorname{diag}(1, 100)$, $\mu_c = \tfrac{1}{4}$, $\mu_s \ge \tfrac{3}{2}$, and $\gamma_{cs} = \gamma_{sc} = 0$, so every regular closed-loop evolution family is uniformly exponentially stable across all admissible trajectories $d : [0, \infty) \to [1, 2]$ (`errataClosedLoop_uniform_exp_stable`, `counterexample_literal_dynamic_obstruction`).
- **Adjusted formulation** (`Papers/arxiv_2609_03136/Defs.lean`, `Papers/arxiv_2609_03136/RegularEvolution.lean`):
  Strengthening  to require reducing invariance of $A_0$, i.e. $P_{\mathcal{V}}(D(A_0)) \subset D(A_0)$ and $A_0 P_{\mathcal{V}} x = P_{\mathcal{V}} A_0 x$ for all $x \in D(A_0)$ (`IsCommonInvisibleReducingSubspace`, which holds automatically for any closed subspace spanned by eigenvectors of $A_0$), restores both Theorem  (`persistence_of_common_invisible_dynamics`) and Corollary  (`dynamic_obstruction_of_common_invisible_reducing`).

## Source & Attribution

- **Title**: Structural Compatibility and Uniform Stability of Temporally Degenerate Parabolic Systems
- **Author**: Amadou Cissé
- **Identifier**: `arXiv:2609.03136v1` ([https://arxiv.org/abs/2609.03136](https://arxiv.org/abs/2609.03136))
- **Copyright**: Copyright © 2026 Amadou Cissé
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty disclaimer**: Provided as-is without warranties of any kind; see CC BY 4.0 Section 5 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation translated and formalized from the `arXiv:2609.03136v1` preprint, including the reducing-subspace refinement and counterexample documented in `## Formalization Notes`.
- **Non-endorsement**: No endorsement of this adaptation or its implementation by the original author is implied.
