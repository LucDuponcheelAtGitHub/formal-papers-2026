# Hypercomplex Method for Solving Nonlinear PDEs (`arXiv:2610.27042`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Unconditional Lean 4 (`v4.36.0`, `module` system) formalization of Vitalii Shpakivskyi's paper *Hypercomplex Method for Solving Nonlinear PDEs* (`arXiv:2610.27042`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.

## Source & Attribution

- **Title**: *Hypercomplex Method for Solving Nonlinear PDEs*
- **Author(s)**: Vitalii Shpakivskyi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2610.27042 (`arXiv:2610.27042v1`); arXiv math.CV (2026)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, theorems, lemmas, remark, corollary, and worked examples in the compiled manuscript `Shpakivskyi-neliniyni-Part-4-eng.tex` (`arXiv:2610.27042`):

- **Pointwise quadratic algebras & monogenicity (Sections 1–2)**: Models $\mathcal{A}_2(u(x,y))$ faithfully with Mathlib's `QuadraticAlgebra ℝ (A (u p)) (B (u p))` (`e₁ = 1`, `e₂ = ω`) and proves equivalence between total-differential monogenicity $d\Phi = \Phi'(\zeta)d\zeta$, the hypercomplex Cauchy–Riemann condition $\Phi_y = \Phi_x e_2$ (Theorem 1), and the nonlinear component system $u_y = A(u) v_x$, $v_y = u_x + B(u) v_x$.
- **Second-order nonlinear PDEs & hodograph linearization (Sections 3–4)**: Eliminates $v$ for $A, B \in C^1(I)$ to derive Theorem 2 ($A(u) u_{yy} = A(u)^2 u_{xx} + A(u) B(u) u_{xy} + A'(u) u_y^2 + (A(u) B'(u) - B(u) A'(u)) u_x u_y$) and its normalized Remark for $A(u) \neq 0$. Develops Lemma 1 and Lemma 2 via the $C^2$ inverse function theorem (`OpenPartialHomeomorph`), deriving the linear hodograph Cauchy–Riemann system (Theorem 3: $x_v = A(u) y_u$, $x_u = y_v - B(u) y_u$), the linear second-order hodograph PDE (Theorem 4: $y_{vv} = A(u) y_{uu} + B(u) y_{uv} + A'(u) y_u$), the converse theorem on simply connected open planar domains via Green's theorem and the planar Poincaré lemma (Theorem 5), and the local one-to-one correspondence (Corollary 1).
- **Explicit PDE families and worked examples (Sections 5–7)**: Verifies every derivative, linear PDE solution, potential $x(u,v)$, Jacobian $K$, implicit algebraic curve, and local monogenic inverse across Example 1 ($A(u) = u, B(u) = 0$; Cases 1.1 and 1.2), Example 2 ($A(u) = 1, B(u) = u$; Cases 2.1 and 2.2), and Example 3 ($A(u) = 1, B(u) = u^2$), together with joint non-vacuity checks on non-degenerate solutions. (Section 8 consists solely of open future-research remarks and has no theorems.)

## Section-to-Module Mapping

| Paper section | Source labels / items | Lean module | Main declarations |
|:--- |:--- |:--- |:--- |
| §§1–2 | Multiplication table , Def. 1, Thm. 1, nonlinear CR system | [Algebra.lean](Papers/arxiv_2610_27042/Algebra.lean) | `algebraElem`, `IsMonogenicOn`, `isMonogenicOn_iff_mul_omega`, `isMonogenicOn_iff_cauchyRiemann`, `partialX`/`partialY`/`partialXX`/`partialXY`/`partialYX`/`partialYY` |
| §4 (Thm. 5 support) | Planar $C^1$ integrability on simply connected domains | [Poincare.lean](Papers/arxiv_2610_27042/Poincare.lean) | `exists_contDiffOn_partial_eq_of_isSimplyConnected` |
| §§3–4 | Thm. 2, Remark, Lemma 1, Lemma 2, Thm. 3, Thm. 4, Thm. 5, Corollary 1 | [Hodograph.lean](Papers/arxiv_2610_27042/Hodograph.lean) | `SolvesNonlinearPde`, `SolvesNormalizedNonlinearPde`, `SolvesHodographCR`, `SolvesLinearHodographPde`, `solvesNonlinearPde_of_isMonogenicOn`, `solvesNormalizedNonlinearPde_of_isMonogenicOn`, `fderiv_symm_comp_fderiv_eq_id`, `exists_c2_inverse_and_partial_eq`, `solvesHodographCR_of_isMonogenicOn`, `solvesLinearHodographPde_of_isMonogenicOn`, `exists_hodographPotential_and_local_monogenic_of_solvesLinearPde`, `local_correspondence_cr_linearPde` |
| §§5–7 | Examples 1 (Cases 1.1–1.2), 2 (Cases 2.1–2.2), 3, non-vacuity witnesses | [Examples.lean](Papers/arxiv_2610_27042/Examples.lean) | `example1_case1_linearPde`, `example1_case1_hodograph_and_monogenic`, `example1_case2_hodograph_and_cubic`, `example2_case1_hodograph_and_implicit`, `example2_case2_hodograph_and_implicit`, `example3_hodograph_and_implicit`, `nonvacuity_theorems_2_to_5_and_corollary1` |
| Umbrella | Root export module | [../arxiv-2610.27042.lean](Papers/arxiv_2610_27042/) | Public re-export of all paper modules |
