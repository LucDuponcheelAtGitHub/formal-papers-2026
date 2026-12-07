# A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Biagio Ricceri, *"A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities"* (`arXiv:2607.17969`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source file: `even.tex` (Biagio Ricceri, *"A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities"*, `arXiv:2607.17969`).

### 1. Integrated oscillation hypothesis in Theorem 1 (`even.tex`, line 72 vs. lines 169–176)

- **Note**: In the statement of Theorem 1 (`even.tex`, line 72), the small-oscillation hypothesis on the perturbation $g \in \mathcal{A}$ is printed in terms of $g(x, t)$ directly:
  $$\int_\Omega \sup_{t \in \mathbf{R}} g(x, t)\,dx - \int_\Omega \inf_{t \in \mathbf{R}} g(x, t)\,dx < \epsilon_\mu^*.$$
  In the proof (`even.tex`, lines 169–176), the perturbation functional $\varphi(u) = -\int_\Omega G(x, u(x))\,dx$ is bounded using the primitive $G(x, t) = \int_0^t g(x, s)\,ds$:
  $$\int_\Omega \inf_{t \in \mathbf{R}} G(x, t)\,dx \le \varphi(u) \le \int_\Omega \sup_{t \in \mathbf{R}} G(x, t)\,dx,$$
  so the oscillation bound must be imposed on $G(x, t)$ rather than on $g(x, t)$:
  $$\int_\Omega \sup_{t \in \mathbf{R}} G(x, t)\,dx - \int_\Omega \inf_{t \in \mathbf{R}} G(x, t)\,dx < \epsilon_\mu^*.$$
- **Counterexample**: On $\Omega = (0, 1) \subset \mathbf{R}$, the constant function $g(x, t) = 1$ belongs to $\mathcal{A}$ and has $\sup_{t \in \mathbf{R}} g(x, t) = \inf_{t \in \mathbf{R}} g(x, t) = 1$, so the printed integral on line 72 equals $0 < \epsilon_\mu^*$ for every $\epsilon_\mu^* > 0$. However, its primitive is $G(x, t) = t$, so $\varphi(u) = -\int_\Omega u(x)\,dx$ is unbounded both above and below on $H^1_0(\Omega)$. This counterexample is formalized in `Papers.arxiv_2607_17969.exists_counterexample_literal_g_oscillation` (`MainTheorem.lean`).
- **Resolution**: In `Papers.arxiv_2607_17969.exists_three_weakSolutions_mul_add` (`MainTheorem.lean`), Theorem 1 is formalized with the integrated oscillation condition on the primitive $G(x, t) = \int_0^t g(x, s)\,ds$, matching `even.tex`, line 169.

### 2. Weak formulation integrand variables (`even.tex`, line 43 vs. line 39)

- **Note**: In `even.tex`, line 43, the weak formulation prints $f(t, u(x))$ and $g(t, u(x))$ as a typographical slip for $f(x, u(x))$ and $g(x, u(x))$ matching display $(P)$ on line 39.
- **Resolution**: `Papers.arxiv_2607_17969.IsWeakSolution` (`Defs.lean`) uses the spatial variable $x$ (`f x (valLp u x)` and `g x (valLp u x)`).

### 3. Extended-real (`ℝ≥0∞`) encoding of `(c)` and the `G`-oscillation bound

- **Note**: In `even.tex` lines 67 and 72/169, the suprema $\sup_{x \in \Omega} |F(x, t)|$, $\sup_{t \in \mathbf{R}} G(x, t)$, and $\inf_{t \in \mathbf{R}} G(x, t)$ are implicitly extended-real-valued before the limit and integral bounds force finiteness. Since $G(x, 0) = 0$ implies $\sup_{t \in \mathbf{R}} G(x, t) \ge 0$ and $-\inf_{t \in \mathbf{R}} G(x, t) = \sup_{t \in \mathbf{R}} (-G(x, t)) \ge 0$ everywhere, $\int_\Omega \sup_t G(x, t)\,dx - \int_\Omega \inf_t G(x, t)\,dx$ equals the sum of two nonnegative Lebesgue integrals in $[0, +\infty]$.
- **Resolution**: In `Papers.arxiv_2607_17969.exists_three_weakSolutions_mul_add` (`MainTheorem.lean`), condition `(c)` and the small-oscillation bound on $G$ are formalized directly in `ℝ≥0∞` (`ENNReal`) via `⨆` and `lintegral`, avoiding Lean real `sSup`/`sInf`/Bochner totalization junk values without adding extra pointwise boundedness or integrability hypotheses.

## Source & Attribution

- **Title**: *A multiplicity theorem for a class of nonlocal elliptic equations involving even nonlinearities*
- **Author(s)**: Biagio Ricceri
- **Copyright**: Copyright © 2026 Biagio Ricceri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.17969 (`arXiv:2607.17969v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification

- **Axioms**: Every declaration in `Papers.arxiv_2607_17969` and its supporting general variational library module `CalculusOfVariations` (`PaperLib/Analysis/CalculusOfVariations/RicceriThreeCritical.lean`) is proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.
- **Statement discrepancy note**: In `even.tex`, line 72 prints the small-oscillation hypothesis in Theorem 1 using `g(x, t)` rather than its primitive $G(x, t) = \int_0^t g(x, s)\,ds$ as used in the proof (lines 169–176). Theorem 1 is formalized with the primitive $G$ (`Papers.arxiv_2607_17969.exists_three_weakSolutions_mul_add`), and a counterexample to the literal lowercase-$g$ condition is formalized in `Papers.arxiv_2607_17969.exists_counterexample_literal_g_oscillation`. See `## Formalization Notes` for details.

## Module Overview

- [`Defs.lean`](Papers/arxiv_2607_17969/Defs.lean): Defines the homogeneous Dirichlet Sobolev space $H^1_0(\Omega)$ (`DirichletH10 Omega`) equipped with the Dirichlet gradient inner product $\langle \nabla u, \nabla v \rangle_{L^2(\Omega)}$, establishes Poincaré and Rellich–Kondrachov compactness embeddings as well as the one-dimensional Morrey embedding, defines the principal Dirichlet eigenvalue $\lambda_1(\Omega)$ and the subcritical Carathéodory nonlinearity class $\mathcal{A}$ (`InClassA`), and defines weak solutions of $(P)$ (`IsWeakSolution`) and the energy functionals $J$ and $\Phi$.
- [`Nemytskii.lean`](Papers/arxiv_2607_17969/Nemytskii.lean): Proves measurability, integrability, Gâteaux/Fréchet directional formulas, and weak-to-norm continuity of the Nemytskii derivative $DN$ for nonlinearities in $\mathcal{A}$.
- [`EnergyPS.lean`](Papers/arxiv_2607_17969/EnergyPS.lean): Proves $C^1$ regularity and sequential weak continuity of $J$ and $\Phi$, identifies weak solutions of $(P)$ with critical points of $\Phi$ (`isWeakSolution_iff_fderiv_energyPhi_eq_zero`), and proves Zeidler's Palais–Smale compactness condition for $\Psi(u) = \frac{1}{2}\|u\|^2 - J(u)$.
- [`StrictMinimax.lean`](Papers/arxiv_2607_17969/StrictMinimax.lean): Constructs a smooth test function $u \in H^1_0(\Omega)$ with $\int_\Omega F(x, u(x))\,dx > 0$ (`exists_integral_primitive_pos`), proves strict positivity of $\eta^*$ (`etaStar_pos`), and establishes the strict minimax inequality `(2)` for $P(u, \lambda)$ (`strict_minimax_auxP`).
- [`MainTheorem.lean`](Papers/arxiv_2607_17969/MainTheorem.lean): Proves Theorem 1 (`exists_three_weakSolutions_mul_add`), instantiates all hypotheses on a concrete non-degenerate one-dimensional domain $\Omega = (0, 1) \subset \mathbb{R}$ (`exists_nonlocal_three_weakSolutions_witness`), and proves the counterexample to the literal lowercase-$g$ oscillation bound (`exists_counterexample_literal_g_oscillation`).
- [`PaperLib/Analysis/CalculusOfVariations/RicceriThreeCritical.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/CalculusOfVariations/RicceriThreeCritical.lean): General reflexive-Banach-space formalization of Ricceri's Three Critical Points Theorem (Arch. Math. 75, 2000, 220–226, Theorem 3) via Ekeland's variational principle and the Ambrosetti–Rabinowitz Mountain Pass theorem, together with strict minimax perturbation bounds (`CalculusOfVariations.strict_minimax_sub_of_osc_lt`), a coupled double-well witness on $\mathbb{R}^2$, and a quadratic sharpness counterexample on $\mathbb{R}$.

## Correspondence with `even.tex`

| Source location | Mathematical item | Lean declaration(s) |
|:--- |:--- |:--- |
| `even.tex` lines 23–26 | Norm $\|u\|$ on $H^1_0(\Omega)$ and principal eigenvalue $\lambda_1$ | `DirichletH10`, `DirichletH10.norm_sq_eq_integral_grad_sq`, `firstDirichletEigenvalue`, `firstDirichletEigenvalue_pos`, `firstDirichletEigenvalue_mul_integral_sq_le` |
| `even.tex` lines 29–37 | Carathéodory nonlinearities, primitive $F(x, t)$, and class $\mathcal{A}$ | `IsCaratheodoryOn`, `primitive`, `InClassA` |
| `even.tex` lines 38–51 | Problem $(P)$, weak solutions, and functionals $J, \Phi$ | `primitiveScalar`, `IsWeakSolution`, `energyJ`, `energyPhi` |
| `even.tex` lines 53–55 | $C^1$ regularity and sequential weak continuity of $J$; critical points of $\Phi$ | `contDiff_energyJ`, `tendsto_energyJ_of_weaklyConvergent`, `contDiff_energyPhi`, `isWeakSolution_iff_fderiv_energyPhi_eq_zero` |
| `even.tex` lines 77–105 | Existence of $u \in H^1_0(\Omega)$ with $\int_\Omega F(x, u(x))\,dx > 0$ and $\eta^* > 0$ | `exists_integral_primitive_pos`, `etaStar`, `etaStar_pos` |
| `even.tex` lines 108–166 | Functional $P(u, \lambda)$, coercivity, and strict minimax inequality `(2)` | `auxP`, `isNormCoercive_auxP`, `strict_minimax_auxP` |
| `even.tex` lines 58–75, 166–180 | Theorem 1 (existence of three weak solutions in a ball of radius $\rho$) | `exists_three_weakSolutions_mul_add`, `exists_nonlocal_three_weakSolutions_witness` |
