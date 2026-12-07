# Finite-Approximate Solvability of Linear Operator Equations (`arXiv:2604.22279`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Nazim I. Mahmudov, *Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record minor mathematical discrepancies and implicit hypotheses encountered when formalizing Nazim I. Mahmudov, *Finite-Approximate Solvability of Linear Operator Equations* (`arXiv:2604.22279`, `COAT_2026.tex`), together with the compiling counterexamples and sharpened statements formalized in `Papers/arxiv_2604_22279/`.

### 1. Coupled Component Coupling in the Unlabelled Range Decomposition (`COAT_2026.tex:70-73, 104-107`)

- **Source statement**: Writing $h = h_0 + h_\perp$ with $h_0 := \pi h \in H_0$ and $h_\perp := (I - \pi)h \in H_0^\perp$, the display in Section 1 (`COAT_2026.tex:70-73`) and Section 2 (`COAT_2026.tex:104-107`) states that $L u = h$ is finite-approximately solvable if and only if
  $$h_0 \in \mathrm{Range}(\pi L) \quad \text{and} \quad h_\perp \in \overline{\mathrm{Range}(L)}.$$
- **Note**: Because the same control $u \in U$ must simultaneously satisfy $\pi(L u) = h_0$ and approximate $h_\perp$ in $H_0^\perp$, the two conditions are neither sufficient nor necessary in general:
  1. *Not sufficient* (`Papers.arxiv_2604_22279.errata_range_criterion_not_sufficient` in `Counterexamples.lean`): Let $H = \mathbb{R}^2$, $U = \mathbb{R}$, $L(t) = (t, t)$, $H_0 = \mathbb{R} \times \{0\}$, and $h = (1, 0)$. Then $h_0 = (1, 0) = \pi(L(1)) \in \mathrm{Range}(\pi L)$ and $h_\perp = (0, 0) \in \overline{\mathrm{Range}(L)}$, yet $\pi(L u) = h_0$ forces $u = 1$, for which $\|L(1) - h\| = \|(0, 1)\| = 1$.
  2. *Not necessary* (`Papers.arxiv_2604_22279.errata_range_criterion_not_necessary` in `Counterexamples.lean`): On the same spaces with $h = (1, 1)$, $u = 1$ solves $L u = h$ exactly, yet $h_\perp = (0, 1) \notin \overline{\mathrm{Range}(L)} = \{(t, t) : t \in \mathbb{R}\}$.
- **Formalized characterization**: `Papers.arxiv_2604_22279.isFiniteApproxSolvable_iff_exists_exact_proj` (`Defs.lean`) establishes the exact equivalence: $L u = h$ is finite-approximately solvable with respect to $H_0$ if and only if there exists $u_0 \in U$ with $\pi(L u_0) = h_0$ such that $h_\perp - (I - \pi)(L u_0) \in \overline{\{L w : w \in U,\ \pi(L w) = 0\}}$.

### 2. Explicit Non-Degeneracy Hypothesis in Theorem 4 (`COAT_2026.tex:156-163` vs. `COAT_2026.tex:167`)

- **Source statement**: The theorem block for Theorem 4 (`COAT_2026.tex:156-163`) states the equivalence between finite-approximate solvability and $\lim_{\alpha \to 0^+} \alpha(\alpha(I - \pi) + \Gamma)^{-1} h = 0$ without explicitly listing $\ker(\Gamma) \cap H_0 = \{0\}$ (or strict positivity of $\Gamma = L L^*$), whereas the first sentence of the proof (`COAT_2026.tex:167`) invokes Proposition 2 with $\ker(\Gamma) \cap \mathrm{Ran}(\pi) = \{0\}$ so that $T_\alpha = \alpha(I - \pi) + \Gamma$ is invertible.
- **Note**: Without $\ker(\Gamma) \cap H_0 = \{0\}$, $T_\alpha$ need not be invertible (`Papers.arxiv_2604_22279.errata_thm1_requires_ker_disjoint` in `Counterexamples.lean`, with $H = U = \mathbb{R}$, $L = 0$, $H_0 = \mathbb{R}$, and $h = 0$).
- **Formalized statements**: Theorem 4 is formalized with the sharp hypothesis `LinearMap.ker (gramOperator L) ⊓ H₀ = ⊥` (`isFiniteApproxSolvable_iff_tendsto_regResidualVec` in `Solvability.lean`) and as a corollary under strict positivity of $\Gamma$ (`isFiniteApproxSolvable_iff_tendsto_regResidualVec_of_isStrictlyPositive`).

### 3. Non-Invertibility of $T_\alpha$ in Example 5 (`COAT_2026.tex:272-290`, line 287)

- **Source statement**: In Example 5 ($H = \ell^2$, $U = \mathbb{R}$, $L(t) = t e_1$, $\pi$ the orthogonal projection onto $\overline{\mathrm{span}}\{e_2, e_3, \dots\}$, $h = e_2$), `COAT_2026.tex:287` states that $(\alpha(I - \pi) + \Gamma)^{-1}$ is a bounded diagonal operator and $\alpha(\alpha(I - \pi) + \Gamma)^{-1} h \to 0$ as $\alpha \to 0^+$.
- **Note**: Because $\Gamma = L L^*$ is the orthogonal projection onto $\mathrm{span}\{e_1\}$ and $I - \pi$ is also the orthogonal projection onto $\mathrm{span}\{e_1\}$, we have $T_\alpha = \alpha(I - \pi) + \Gamma = (\alpha + 1)(I - \pi)$, so $T_\alpha e_k = 0$ for every $k \ge 2$ and $T_\alpha$ is not invertible for any $\alpha \in \mathbb{R}$.
- **Formalized results**: `Papers.arxiv_2604_22279.ex1_not_isFiniteApproxSolvable` and `Papers.arxiv_2604_22279.ex1_not_isUnit_regOperator` (`Counterexamples.lean`) verify both the failure of finite-approximate solvability and the non-invertibility of $T_\alpha$ in Example 5. In addition, `ex1StrictPos_not_isUnit_regOperator` constructs the diagonal operator $L(e_n) = \frac{1}{n} e_n$ on $\ell^2$ whose $\Gamma = L L^*$ is strictly positive while $T_\alpha$ still fails to have a bounded inverse on $\ell^2$.

### 4. Subspace Closure and Completeness Notes in Example 9 (`COAT_2026.tex:378-382`, line 379)

- **Source statement**: Example 9 (`COAT_2026.tex:379`) describes $H_0 = H^1(0, 1)$ as a closed subspace of $H = L^2(0, 1)$ and takes $H_n = \mathrm{span}\{1, \sin(2\pi x), \dots, \sin(2\pi n x)\}$ as a Galerkin approximation to $H^1(0, 1)$.
- **Note**: Under the $L^2(0, 1)$ norm, $H^1(0, 1)$ is dense rather than closed (its $L^2$-closure is all of $L^2(0, 1)$), and the closed linear span of $\{1\} \cup \{\sin(2\pi k x)\}_{k \ge 1}$ in $L^2(0, 1)$ is a proper closed subspace (orthogonal to $\{\cos(2\pi k x)\}_{k \ge 1}$).
- **Formalized results**: `Galerkin.lean` defines $H_n$ as `galerkinTrigSubspace n` and sets $H_0$ to the closed $L^2(0, 1)$-closure `galerkinTrigLimitSubspace` of $\bigcup_{n \in \mathbb{N}} H_n$, proving strong convergence of the projections and diagonal Galerkin convergence in `example4_galerkin_convergence`.

## Source & Attribution

- **Title**: *Finite-Approximate Solvability of Linear Operator Equations*
- **Author(s)**: Nazim I. Mahmudov
- **Copyright**: Copyright © 2026 Nazim I. Mahmudov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.22279v1 (`arXiv:2604.22279v1`); submitted 2026-04-24, updated 2026-04-27 (`arXiv math.DS`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

For bounded linear operators $L \colon U \to H$ between real or complex Hilbert spaces and an orthogonal projection $\pi$ onto a finite-dimensional subspace $H_0 \subseteq H$, the paper studies *finite-approximate solvability* of $L u = h$: for every $\varepsilon > 0$, there exists $u_\varepsilon \in U$ satisfying $\|L u_\varepsilon - h\| < \varepsilon$ and $\pi(L u_\varepsilon - h) = 0$.

Every definition, proposition, theorem, counterexample, and Galerkin approximation result from `COAT_2026.tex` is formalized in `namespace Papers.arxiv_2604_22279` under standard Lean axioms. Minor statement discrepancies identified during formalization (such as the explicit non-degeneracy hypothesis $\ker(\Gamma) \cap H_0 = \{0\}$ in Theorem 4 and the sharpened range decomposition criterion) are documented with compiling counterexamples in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2604_22279.lean`](Papers/arxiv_2604_22279/): top-level export module importing all paper components.
- [`Papers/arxiv_2604_22279/Defs.lean`](Papers/arxiv_2604_22279/Defs.lean):
  - `gramOperator` ($\Gamma = L L^*$), `regOperator` ($T_\alpha = \alpha(I - \pi) + \Gamma$), and `qOperator` ($Q_\alpha = I - \alpha(\alpha I + \Gamma)^{-1}\pi$).
  - `regResolventVec` ($z_\alpha = T_\alpha^{-1} h$), `regControlVec` ($u_\alpha = L^* z_\alpha$), and `regResidualVec` ($y_\alpha = \alpha z_\alpha$).
  - `IsFiniteApproxSolvable` (Definition 1) and equivalent characterizations (`isFiniteApproxSolvable_iff_orthogonalProjectionOnto`, `isFiniteApproxSolvable_iff_mem_closure`, `isFiniteApproxSolvable_iff_exists_exact_proj`).
- [`Papers/arxiv_2604_22279/Solvability.lean`](Papers/arxiv_2604_22279/Solvability.lean):
  - `isUnit_regOperator_of_ker_inf_eq_bot` and `isUnit_regOperator`: bounded-below coercivity and invertibility of $T_\alpha$ for $\alpha > 0$ (Proposition 2).
  - `isUnit_qOperator_of_ker_inf_eq_bot` and `isUnit_qOperator`: invertibility of $Q_\alpha$ for $\alpha > 0$ (Proposition 3).
  - `gramOperator_comp_regOperator_inverse`, `apply_regControlVec_eq`, `starProjection_apply_regControlVec`, `apply_regControlVec_sub_eq`, and `norm_apply_regControlVec_sub_le`: resolvent and control identities.
  - `tikhonov_constrained_identity`, `isFiniteApproxSolvable_iff_tendsto_regResidualVec`, and `isFiniteApproxSolvable_iff_tendsto_regResidualVec_of_isStrictlyPositive`: characterization of finite-approximate solvability via $\lim_{\alpha \to 0^+} \alpha T_\alpha^{-1} h = 0$ (Theorem 4).
- [`Papers/arxiv_2604_22279/Counterexamples.lean`](Papers/arxiv_2604_22279/Counterexamples.lean):
  - Example 5 (`ex1_not_isFiniteApproxSolvable`, `ex1_not_isUnit_regOperator`, `ex1StrictPos_not_isUnit_regOperator`): failure when $\pi$ has infinite rank on $\ell^2$.
  - Example 6 (`ex2Gamma_ne_gramOperator`, `ex2_counterexample_equivalence`): failure when $\Gamma \ge 0$ is not of the form $L L^*$ on $\mathbb{R}^3$.
  - Example 7 (`ex3Pi_not_idempotent`, `tendsto_ex3Residual`, `ex3_constraint_fails`): failure when $\pi$ is not idempotent on $\mathbb{R}^2$.
  - Counterexamples for the source notes logged in `## Formalization Notes` (`errata_range_criterion_not_sufficient`, `errata_range_criterion_not_necessary`, `errata_thm1_requires_ker_disjoint`).
- [`Papers/arxiv_2604_22279/Galerkin.lean`](Papers/arxiv_2604_22279/Galerkin.lean):
  - `tendsto_starProjection_of_monotone_iSup_closure`: strong convergence $\pi_n x \to \pi x$ for increasing subspaces with dense union.
  - `galerkinResolventVec`, `galerkinControlVec`, `apply_galerkinControlVec_eq`, `starProjection_galerkinControlVec`, `tendsto_galerkinControlVec_fixed_level`, and `exists_diagonal_galerkinControlVec`: finite-level exact constraints and diagonal convergence (Section 3).
  - `L2UnitInterval`, `trigBasisElem`, `galerkinTrigSubspace`, `galerkinTrigLimitSubspace`, and `example4_galerkin_convergence`: trigonometric Galerkin approximation on $L^2(0, 1)$ (Example 9).
