# On Strong Bi-Lipschitz Triviality of Deformations (`arXiv:2609.17034`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Debomita Chakraborty and Saurabh Trivedi, *On Strong Bi-Lipschitz Triviality of Deformations* (`arXiv:2609.17034`).

## Formalization Notes

All mathematical definitions, intermediate estimates, and main propositions (Propositions 2.1, 2.2, and 2.3) in the compiled LaTeX source (`StrongTriviality.tex`, lines 1–513) are mathematically sound and formalized directly in Lean 4 without modification.

### Minor Editorial & TeX Notes

1. **Domain dimension typo in Introduction (`StrongTriviality.tex:51`)**: Following the introduction of $f : (\mathbb{R}^n, 0) \to (\mathbb{R}, 0)$ on line 50 and preceding $H : (\mathbb{R}^n \times \mathbb{R}, 0) \to (\mathbb{R}^n \times \mathbb{R}, 0)$ on line 54, line 51 prints $F : (\mathbb{R} \times \mathbb{R}, 0) \to (\mathbb{R}, 0)$ instead of $F : (\mathbb{R}^n \times \mathbb{R}, 0) \to (\mathbb{R}, 0)$. `IsOneParamDeformation` in `Papers/arxiv_2609_17034/Defs.lean` uses the intended domain `EuclideanSpace ℝ (Fin n) × ℝ → ℝ` matching lines 50 and 54.
2. **Repeated word in Introduction prose (`StrongTriviality.tex:75`)**: Line 75 reads *"that is the strong bi-Lipschitz triviality of a deformation does not imply strong bi-Lipschitz triviality"*, where the first occurrence is a typographical slip for *"bi-Lipschitz triviality"* (as stated accurately in the Abstract, line 46).
3. **Post-`\end{document}` draft material (`StrongTriviality.tex:514-674`)**: Lines 514–674 appear after `\end{document}` (line 513) and contain an alternative contraction-mapping sketch for Proposition 2.2 that is excluded from the compiled document and therefore not part of the formalized paper scope.

## Source & Attribution

- **Title**: *On Strong Bi-Lipschitz Triviality of Deformations*
- **Author(s)**: Debomita Chakraborty, Saurabh Trivedi
- **Copyright**: Copyright © 2026 Debomita Chakraborty, Saurabh Trivedi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.17034 (`arXiv:2609.17034v1`); arXiv math.MG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled mathematical definitions, supporting estimates, and main propositions (Propositions 2.1, 2.2, and 2.3, together with the isolated critical point property of each time slice and the combined main theorem) are formalized completely and unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms.

## Mathematical Overview

The Lipschitz Thom–Levine criterion asserts that if a one-parameter deformation $F : (\mathbb{R}^n \times \mathbb{R}, 0) \to (\mathbb{R}, 0)$ of a smooth function germ $f : (\mathbb{R}^n, 0) \to (\mathbb{R}, 0)$ admits a time-dependent spatial vector field $v(x, t)$ that is locally Lipschitz in $x$ uniformly with respect to $t$, continuous in $t$, vanishes at $x = 0$, and satisfies
$$\frac{\partial F}{\partial t}(x, t) + \sum_{i=1}^n v_i(x, t)\frac{\partial F}{\partial x_i}(x, t) = 0,$$
then integrating $v$ produces a bi-Lipschitz trivialization of $F$ (*strong bi-Lipschitz triviality*).

Chakraborty and Trivedi show that the converse fails in general by constructing, for any $0 < \varepsilon < 1$, the two-variable deformation
$$F_\varepsilon(x, y, t) = \rho(\kappa_\varepsilon(x, t)) + y^2$$
of $f_0(x, y) = \rho(x) + y^2$, where $\rho(u) = e^{-1/u^2}$ for $u \neq 0$ ($\rho(0) = 0$) and
$$\kappa_\varepsilon(x, t) = \begin{cases} x + \varepsilon \dfrac{tx}{\sqrt{x^2 + t^2}}, & (x, t) \neq (0, 0), \\ 0, & (x, t) = (0, 0). \end{cases}$$

1. **Smoothness (`Smoothness.lean`, Proposition 2.1)**: Although $\kappa_\varepsilon$ is not differentiable at $(0, 0)$ (having distinct directional limits $1 \pm \varepsilon / \sqrt{2}$ along $(1, 1)$), its positive homogeneity of degree $1$ yields $\|D^m \kappa_\varepsilon(z)\| \le C_m \|z\|^{1 - m}$ for $z \neq 0$, while Cauchy's flat function $\rho$ satisfies $|\rho^{(j)}(u)| \le C_{j,N}|u|^N$. Combining these via the iterated chain rule shows $\|D^m (\rho \circ \kappa_\varepsilon)(z)\| \le C_{m,L}\|z\|^L$ for all $L \ge 0$, proving that $F_\varepsilon \in C^\infty(\mathbb{R}^2 \times \mathbb{R})$. Moreover, $(0, 0)$ is the unique critical point of $(x, y) \mapsto F_\varepsilon(x, y, t)$ for every fixed $t \in \mathbb{R}$.
2. **Bi-Lipschitz Triviality (`BiLipschitzTriviality.lean`, Proposition 2.2)**: Mean-value estimates on $\partial_x \kappa_\varepsilon$ and $\partial_t \kappa_\varepsilon$ show that $(x, t) \mapsto (\kappa_\varepsilon(x, t), t)$ and its inverse $(u, t) \mapsto (\psi_\varepsilon(u, t), t)$ are globally Lipschitz, so $\Phi_\varepsilon(x, y, t) = (\kappa_\varepsilon(x, t), y, t)$ is a parameter-preserving global bi-Lipschitz homeomorphism satisfying $F_\varepsilon(\Phi_\varepsilon^{-1}(u, v, t)) = f_0(u, v)$.
3. **Failure of Strong Bi-Lipschitz Triviality (`NotStronglyTrivial.lean`, Proposition 2.3)**: Along the spatial axis $(x, 0, 0)$ with $x \neq 0$, the Thom–Levine PDE forces $\rho'(x)(\varepsilon \operatorname{sgn}(x) + v_1(x, 0, 0)) = 0$. Since $\rho'(x) = 2x^{-3}e^{-1/x^2} \neq 0$, this yields $v_1(x, 0, 0) = -\varepsilon \operatorname{sgn}(x)$, which has a jump discontinuity of size $2\varepsilon > 0$ at $x = 0$, contradicting continuity (and hence Lipschitz continuity) of $v$.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2609_17034/Defs.lean`](Papers/arxiv_2609_17034/Defs.lean) | Definitions of `IsOneParamDeformation`, `IsBiLipschitzTrivial`, `IsStronglyBiLipschitzTrivial`, `rho`, `kappa`, `centralGerm`, `counterexampleDefm`, and `counterexampleSlice` |
| [`Papers/arxiv_2609_17034/Smoothness.lean`](Papers/arxiv_2609_17034/Smoothness.lean) | Proposition 2.1 (`counterexampleDefm_contDiff`), `counterexampleDefm_isOneParamDeformation`, and `counterexampleSlice_isolated_critical_point` |
| [`Papers/arxiv_2609_17034/BiLipschitzTriviality.lean`](Papers/arxiv_2609_17034/BiLipschitzTriviality.lean) | Proposition 2.2 (`counterexampleDefm_isBiLipschitzTrivial`), `forwardTriv_biLipschitzWith`, and `inverseTriv_biLipschitzWith` |
| [`Papers/arxiv_2609_17034/NotStronglyTrivial.lean`](Papers/arxiv_2609_17034/NotStronglyTrivial.lean) | Proposition 2.3 (`counterexampleDefm_not_isStronglyBiLipschitzTrivial`) and joint non-vacuity check (`exists_stronglyBiLipschitzTrivial_nontrivial`) |
| [`Papers/arxiv_2609_17034/MainTheorem.lean`](Papers/arxiv_2609_17034/MainTheorem.lean) | Combined main theorems (`counterexampleDefm_main_properties` and `exists_biLipschitzTrivial_not_stronglyBiLipschitzTrivial`) |
