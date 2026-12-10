# Quantum Behaviors Are Not Semialgebraic (`arXiv:2609.18865v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Quantum Behaviors Are Not Semialgebraic*
- **Author(s)**: Minbo Gao, Zhengfeng Ji, Chenghua Liu
- **Copyright**: Copyright © 2026 Minbo Gao, Zhengfeng Ji, Chenghua Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.18865 (`arXiv:2609.18865v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete Lean 4 formalization of Minbo Gao, Zhengfeng Ji, and Chenghua Liu, *"Quantum Behaviors Are Not Semialgebraic"* (`arXiv:2609.18865v1`, `prl-Nonsemialgebraicity.tex`), built strictly inside `namespace Papers.arxiv_2609_18865` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with `sorry`-free proofs verified purely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization establishes that in the four-input, binary-output bipartite Bell scenario:

1. **Exact polynomial slice (`thm:main`, `eq:exact`, `supp:thm:exact`)**: for every correlation set $C$ satisfying $C_q \subseteq C \subseteq C_{qc}$ (including $C_q$, mixed-state POVM correlations, $C_{qa} = \overline{C_q}$, and $C_{qc}$),
   $$\{\alpha \in (1, 2) : p_\alpha \in C\} = \{2 - 2/m : m \ge 3\}.$$
2. **Nonsemialgebraicity (`thm:main`, `supp:cor:nonsemi`)**: every such set $C$ (in particular $C_q$, $C_{qa}$, $C_{qc}$) is nonsemialgebraic over $\mathbb{R}$.
3. **Failure of semianalyticity at a classical point (`thm:main`, `supp:prop:analytic`)**: $p_2$ is Bell-local (`curveBehavior_two_mem_localCorrelations`), yet none of $C_q \subseteq C \subseteq C_{qc}$ is semianalytic at $p_2$ (no open neighborhood of $p_2$ admits a finite real-analytic Boolean description). On the punctured domain $\alpha < 2$ and via unbounded real auxiliary variables, punctured/unbounded analytic descriptions do exist (`punctured_sin_zero_iff_discreteAlpha`, `unbounded_analytic_lift_iff_discreteAlpha`).
4. **No finite semialgebraic or SDP lifts (`eq:lift`, `supp:cor:lifts`)**: no $C$ with $C_q \subseteq C \subseteq C_{qc}$ is the projection of a finite-dimensional real semialgebraic set or admits a finite real symmetric or complex Hermitian affine SDP representation.
5. **Unavoidable tail intervals (`cor:tail`, `supp:prop:tail`, `eq:tail`)**: every semialgebraic outer approximation $R \supseteq C_q$ contains an entire open interval $p_{(\beta, 2)}$ with $\beta \in (1, 2)$, including non-discrete behaviors outside $C_{qc}$; this applies unconditionally to every finite NPA level $\mathcal{Q}_\ell$ and to the almost-quantum set $\tilde{\mathcal{Q}}$, strictly separating each $\mathcal{Q}_\ell$ and $\tilde{\mathcal{Q}}$ from $C_{qa}$ and $C_{qc}$.
6. **Physical consequences and scenario thresholds (`supp:sec:physical`)**:
   - **Local correlators (`supp:prop:local-correlators`)**: $p_\alpha$ is Bell nonlocal for every $\alpha \in (1, 2)$, while its binary correlator matrix admits a classical local model with zero single-party means (`localCorrelatorModel`).
   - **Dimension growth (`supp:cor:dimension`, `eq:dimension`, `supp:eq:dimension-bounds`)**: every finite-dimensional realization (even with mixed states or arbitrary measurable shared randomness) of $p_{2-2/m}$ requires local quantum dimensions at least $q_m = m / \gcd(m, 2)$, with $q_m \le D_m^{\mathrm{sr}} \le m$ and $q_m \le D_m \le 24m$.
   - **Exact four-input synchronous threshold (`supp:cor:synchronous-threshold`)**: unconditionally proving Russell's three-input collapse, $C_q^{\mathrm{sync}}(n, 2) = C_{qa}^{\mathrm{sync}}(n, 2) = C_{qc}^{\mathrm{sync}}(n, 2)$ is semialgebraic for all $n \le 3$, whereas all three synchronous sectors are nonsemialgebraic for all $n \ge 4$.
   - **Larger Bell scenarios (`supp:cor:larger-scenarios`)**: nonsemialgebraicity transfers to all scenarios with $n_A, n_B \ge 4$ and $m_A, m_B \ge 2$.

## Verification & Scope

- **Axioms**: Every theorem in `Papers/arxiv_2609_18865/` (and its helper leaf [`WeylCriterion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Spectral/WeylCriterion.lean)) depends exclusively on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero non-standard axioms or `megatheorem`s are used.
- **Note on non-mathematical plot/meta items**: Schematic figure visualization (, schematic threshold marker) and historical background citations mentioned only in introductory prose (e.g., Slofstra's nonclosure theorem, $\mathrm{MIP}^* = \mathrm{RE}$, undecidability) are outside the proved results of this paper and are not asserted as theorems here; Lemma  explicitly proves $C_q \subseteq C_{qa} \subseteq C_{qc}$ without assuming equality or strictness.

## Module Map

| File | Mathematical Content | Source Labels |
|:--- |:--- |:--- |
| [`Papers/arxiv_2609_18865.lean`](Papers/arxiv_2609_18865/) | Umbrella export module | — |
| [`WeylCriterion.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Spectral/WeylCriterion.lean) | Reusable self-adjoint spectral reflection for sums of projections (`PaperLib`) |  |
| [`Models.lean`](Papers/arxiv_2609_18865/Models.lean) | Bipartite models (`C_q`, `C_{qa}`, `C_{qc}`), synchrony, nonsignaling, local polytope, POVMs, shared randomness | ,  |
| [`ScenarioTransfer.lean`](Papers/arxiv_2609_18865/ScenarioTransfer.lean) | Scenario embedding `embedBehavior` and left-inverse `restrictBehavior` |  |
| [`QuadraticCurve.lean`](Papers/arxiv_2609_18865/QuadraticCurve.lean) | Quadratic family `curveBehavior α`, witness `F`, `p_2 ∈ Local`, local correlator model | , ,  |
| [`Dilations.lean`](Papers/arxiv_2609_18865/Dilations.lean) | Binary POVM dilation, GNS subsequence limit, `C_q = MixedPOVM`, `C_q ⊆ C_{qa} ⊆ C_{qc}` | ,  |
| [`FourProjections.lean`](Papers/arxiv_2609_18865/FourProjections.lean) | Spectral reflection, quantization `α = 2 - 2/m`, `m × m` projection blocks, KRS classification | , , ,  |
| [`LiftsAndNPA.lean`](Papers/arxiv_2609_18865/LiftsAndNPA.lean) | Semialgebraicity of lifts/SDPs, NPA hierarchy `Q_ℓ`, almost-quantum `Q_{1+AB}`, punctured analytic witnesses | , , Remark L1128–1142 |
| [`ExactSlice.lean`](Papers/arxiv_2609_18865/ExactSlice.lean) | Moment identity on GNS closure `K`, `24m`-dim `S_4` construction, exact slice | , ,  |
| [`DimensionBounds.lean`](Papers/arxiv_2609_18865/DimensionBounds.lean) | Reduced denominator `q_m`, Schmidt rank integrality (pure/mixed/shared), dimension scaling | ,  |
| [`RussellTwoProj.lean`](Papers/arxiv_2609_18865/RussellTwoProj.lean) | Two-projection functional calculus envelope and endpoint inequalities |  |
| [`RussellThreeInput.lean`](Papers/arxiv_2609_18865/RussellThreeInput.lean) | Unconditional synchronous 3-input collapse `C_q = C_{qa} = C_{qc}` and semialgebraicity (`n ≤ 3`) |  |
| [`Obstructions.lean`](Papers/arxiv_2609_18865/Obstructions.lean) | Nonsemialgebraicity, failure of semianalyticity, no finite lifts, tail intervals, thresholds | , , , , ,  |

## Related formalizations

- [https://github.com/liuchliuch/nonsemialgebraic-quantum-behaviors-lean](https://github.com/liuchliuch/nonsemialgebraic-quantum-behaviors-lean) — Independent Lean 4 formalization referencing arXiv:2609.18865.
