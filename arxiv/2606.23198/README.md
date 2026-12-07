# Incremental Learning in Mirror Flows (`arXiv:2606.23198`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Incremental Learning in Mirror Flows** by Raphaël Berthier and Loucas
Pillaud-Vivien (`arXiv:2606.23198`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external `megatheorem` axioms.

## Formalization Notes

Source: Raphaël Berthier and Loucas Pillaud-Vivien, *Incremental Learning in Mirror Flows*,
`arXiv:2606.23198` (`mirror-flows.tex`).

### 1. Range-Confinement Condition in Proposition 3.4

- **Source location**: Section 3.1, Proposition 3.4 (`\label{prop:equivalences-mf-gf}`,
  `mirror-flows.tex`, lines 184–198), and its proof in Section 5.1
  (`\label{sec:proof-equivalences-mf-gf}`, lines 630–643) in `arXiv:2606.23198`.
- **Statement in source**: For a positive semidefinite matrix $M \in \mathbb{R}^{d \times d}$,
  $q \in \mathrm{Span}\,M$, $h \in \Gamma_0(\mathbb{R}^d)$ with closed domain, and any trajectory
  $w : \mathbb{R}_{\ge 0} \to \mathbb{R}^d$ satisfying
  $w(0) \in \mathrm{ri}\,\mathrm{dom}\,h^* + \mathrm{Span}\,M$, Proposition 3.4 asserts the
  unconditional equivalence of:
  - `(a)` $w$ is a solution of the mirror flow with mirror potential $h$ and
    loss $\ell$;
  - `(b)` for a.e. $t \ge 0$, $w$ is differentiable at $t$ and
    $\frac{\mathrm{d}w}{\mathrm{d}t}(t) + M \partial \Phi(w(t)) \ni 0$;
  - `(c)` $u(t) = (M^\dagger)^{1/2}(w(t) - w(0))$ is differentiable at a.e.
    $t \ge 0$ and satisfies $\frac{\mathrm{d}u}{\mathrm{d}t}(t) + \partial \varphi(u(t)) \ni 0$,
    where $\varphi(u) = h^*(w(0) + M^{1/2} u) - \langle (M^\dagger)^{1/2} q, u \rangle$.
- **Mathematical note**: Equivalence `(a) ⇔ (b)` holds without any further assumption on $w$.
  However, when $\ker M \neq \{0\}$, the implication `(c) ⇒ (a)` (and `(c) ⇒ (b)`) requires the
  range-confinement relation $w(t) - w(0) \in \mathrm{Span}\,M$ (equivalently,
  $w(t) = w(0) + M^{1/2} u(t)$ for all $t \ge 0$, which the prose immediately following
  Proposition 3.4 on line 200 and the proof on lines 634 and 637 implicitly use). Without
  $w(t) - w(0) \in \mathrm{Span}\,M$, $(M^\dagger)^{1/2}$ annihilates $\ker M = (\mathrm{Span}\,M)^\perp$,
  so adding a non-constant drift in $\ker M$ leaves $u(t)$ unchanged while breaking
  $\frac{\mathrm{d}w}{\mathrm{d}t}(t) = -(M x(t) - q) \in \mathrm{Span}\,M$.
- **Concrete counterexample (`Papers.arxiv_2606_23198.not_equivalences_mirrorFlow_subgradientFlow_unconditional`
  in `Papers/arxiv_2606_23198/MirrorFlow.lean`)**: On $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`),
  take $M = \mathrm{diag}(1, 0) \succeq 0$, $q = (1, 0) \in \mathrm{Span}\,M$,
  $h(x) = \frac{1}{2}\|x\|^2 \in \Gamma_0(\mathbb{R}^2)$ (with closed domain $\mathbb{R}^2$ and
  $h^* = h$, so $w(0) = (0, 0) \in \mathrm{ri}\,\mathrm{dom}\,h^* + \mathrm{Span}\,M$), and the
  smooth globally Lipschitz trajectory $w(t) = (1 - e^{-t}, t)$. Then
  $u(t) = (M^\dagger)^{1/2}(w(t) - w(0)) = (1 - e^{-t}, 0)$ satisfies item `(c)` everywhere on
  $\mathbb{R}_{\ge 0}$, yet $w'(t) = (e^{-t}, 1) \notin \mathrm{Span}\,M$, so $w$ satisfies neither
  `(a)` nor `(b)`. Note that all downstream results in the paper (in particular Theorem 3.5 and
  Theorem 3.8) remain unaffected because any locally absolutely continuous / Lipschitz solution of
  `(a)` or `(b)` automatically satisfies $w(t) - w(0) \in \mathrm{Span}\,M$, and existence defines
  $w(t) = w(0) + M^{1/2} u(t)$ directly in $w(0) + \mathrm{Span}\,M$.
- **Formalized statements in `Papers/arxiv_2606_23198/MirrorFlow.lean`**:
  - `isMirrorFlow_iff_isPreconditionedDualFlow` (and `_euclidean`): unconditional equivalence
    `(a) ⇔ (b)`.
  - `mem_range_sub_of_lipschitz_of_isMirrorFlow`: automatic range confinement
    $\forall t \ge 0,\, w(t) - w(0) \in \mathrm{Span}\,M$ for any Lipschitz trajectory satisfying
    `(a)` (or `(b)`).
  - `equivalences_mirrorFlow_of_mem_range` (and `_euclidean`): full equivalence `(a) ⇔ (b) ⇔ (c)`
    under $\forall t \ge 0,\, w(t) - w(0) \in \mathrm{Span}\,M$.
  - `equivalences_mirrorFlow_lipschitz` (and `_euclidean`): for Lipschitz trajectories on
    $[0, \infty)$, `(a)` is equivalent to `(b)` and to the conjunction of `(c)` with
    $\forall t \ge 0,\, w(t) - w(0) \in \mathrm{Span}\,M$.
  - `equivalences_mirrorFlow_of_ker_eq_bot` (and `_euclidean`): unconditional equivalence
    `(a) ⇔ (b) ⇔ (c)` when $\ker M = \{0\}$.

## Source & Attribution

- **Title**: *Incremental Learning in Mirror Flows*
- **Author(s)**: Raphaël Berthier, Loucas Pillaud-Vivien
- **Copyright**: Copyright © 2026 Raphaël Berthier, Loucas Pillaud-Vivien (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23198 (`arXiv:2606.23198v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, lemma, proposition, theorem, running example, and application in
`mirror-flows.tex` (`arXiv:2606.23198`) — including the cited
convex-analytic and variational-convergence prerequisites (Brézis's subgradient-flow existence,
uniqueness, and minimal-norm subgradient selection theorem, Attouch's Mosco–Fenchel bicontinuity
proposition, and Attouch's evolutionary convergence theorem for subgradient flows under Mosco
convergence) — is proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms, zero `megatheorem`s, and zero open-conjecture hypotheses.

Purely numerical `SciPy`/`CVXPY` simulation routines and empirical trajectory plots (Figures 1–7,
Appendix C.1, the empirical seed plots in Appendix C.2, and Appendix C.4) are computational
illustrations rather than mathematical theorems; the analytical matrix-factorization ODE, the
factor-$4$ isotropic rate relation, and a concrete $d = 2$ non-equivalence theorem from Section
4.2.2 and Appendix C.2 are formalized in `MatrixConeLimiting.lean`. See `## Formalization Notes` for one
statement note on range confinement in Proposition 3.4 when $\ker M \neq \{0\}$.

## Module Map

All declarations reside in `namespace Papers.arxiv_2606_23198` and are re-exported by
`Papers/arxiv_2606_23198.lean`:

| Module | Source sections & labels | Mathematical content |
|:--- |:--- |:--- |
| `ConvexPrelims.lean` | Sec. 2 (`sec:notations`), Sec. 5.1 (`lem:subdiff`), App. A (`prop:translation-conjugate`, `prop:conjugate_composition`) | $\Gamma_0(E)$ calculus on `TauCeti.fenchelConjugate` and `TauCeti.subdifferential`, relative interiors, spectral PSD square roots and Moore–Penrose pseudoinverses (`IsSymmPSD`, `psdSqrt`, `psdPinverse`), Fenchel translation/composition rules, and reduced mirror-potential subdifferentials. |
| `SubgradientFlow.lean` | Sec. 5.2.1 (`def:sol-subgradient-flow`, `thm:brezis`), Sec. 5.3.1 (`def:mosco`, `ex:mosco`, `prop:mosco-fenchel`, `ex:mosco-conjugate`) | Convex subgradient flows, Brézis existence/uniqueness and minimal-norm selection via EVI semigroups, continuous-parameter Mosco convergence as $\varepsilon \to 0^+$, Mosco–Fenchel bicontinuity, $(\varepsilon h)^* \to \sigma_C$, and subdifferential graph closure. |
| `EvolutionaryConvergence.lean` | Sec. 5.3.1 (`thm:gamma_convergence`) | Attouch's evolutionary convergence theorem under Mosco convergence: uniform convergence on $[0, T]$ and $t\,\mathrm{d}t$-weighted $L^2$ convergence of time derivatives. |
| `MoscoRecession.lean` | Sec. 5.3.2 (`lem:mosco_recessions`), App. A (`lem:mosco_recessions_rec`, Lemma A.4) | Mosco stability under $M^{1/2}$ precomposition and affine-aligned convergent translations, and Mosco convergence $\varphi^\varepsilon \to \varphi$ of the rescaled dual mirror-flow potentials. |
| `MirrorFlow.lean` | Sec. 3.1 (`eq:mirror-flow`, `def:mirror-flow`, `prop:equivalences-mf-gf`, `thm:existence-mirror-flow`), Sec. 5.1–5.2 | Smooth and non-smooth quadratic-loss mirror flows, dual subgradient-flow equivalences (and singular-$M$ range-confinement counterexample), existence/uniqueness of Lipschitz dual solutions, and a.e. primal minimization $x(t) \in \mathrm{Argmin}_{y \in \partial h^*(w(t))} \ell(y)$. |
| `LimitingMirrorFlow.lean` | Sec. 3.2 (`sec:limiting`, `eq:limit_mirror_flow`, `thm:main`), Sec. 5.3.2 (`subsec:proof-main`) | Space-time rescaled trajectories and the main singular-initialization limiting theorem: uniform dual convergence on $[0, S]$, $L^2(s\,\mathrm{d}s)$ gradient convergence, $L^1(s\,\mathrm{d}s)$ loss convergence, essential pointwise accumulation-point optimality, and invertible-$M$ $L^2(s\,\mathrm{d}s)$ primal convergence. |
| `LogisticExample.lean` | Sec. 3.1–3.2 (`ex:logistic-1` to `ex:logistic-5`, `eq:logistic-primal`) | All five installments of the logistic differential equation running example, proved both via `limiting_mirrorFlow_of_ker_eq_bot` and via closed-form sigmoid asymptotics. |
| `OrthantEntropy.lean` | Sec. 4.1.1 (`subsec:diagonal`, `eq:diagonal-limit-dual`), Sec. 4.1.2 / App. B | Non-negative orthant entropic mirror potential, support/indicator duality, active-set sparsity characterization, limiting orthant mirror flow from $x_0^\varepsilon = \varepsilon \mathbf{1}$, and weighted $\ell_1$ mirror potentials. |
| `SymmetricDLN.lean` | Sec. 4.1.2 (`subsec:diagonal_nn`, `eq:dln-symmetric`, `eq:dln-symmetric-x`, `it:dln-1`, `it:dln-2`) | Symmetric two-layer diagonal linear network ODE, global existence/uniqueness, smooth mirror-flow reduction, limiting theorem, and $u_0^\varepsilon = \sqrt{\varepsilon}\,\mathbf{1}$ instantiation. |
| `AsymmetricDLN.lean` | Sec. 4.1.2 (`eq:dln-asymmetric`, `thm:dln-asym`, `eq:iss`), App. B (`sec:proof-dln-asym`) | Asymmetric two-layer diagonal linear network ODE, global existence/uniqueness, lifted $(x^{\mathrm{pos}}, x^{\mathrm{neg}})$ orthant mirror-flow reduction, conservation of $x^{\mathrm{pos}} \circ x^{\mathrm{neg}}$, limiting weighted-$\ell_1$ mirror flow, and inverse scale space specialization. |
| `MatrixCone.lean` | Sec. 4.2.1 (`subsec:matrix`) | Real symmetric matrix space $\mathcal{S}^d$ (`Matrix.SymmFrobenius (Fin d)`) with trace inner product, positive/negative (semi)definite cones on `ProperCone.psdCone (Fin d)`, von Neumann entropic potential $\mathrm{Tr}(X\log X - X)$, $\Gamma_0(\mathcal{S}^d)$ membership, and Klein conjugate $\mathrm{Tr}(\exp W)$. |
| `MatrixConeLimiting.lean` | Sec. 4.2.1–4.2.2 (`subsec:matrix`), App. C.2 (`app:MMcomp`) | PSD/NSD support duality, low-rank subdifferential $\partial \iota_{\mathcal{S}_-^d}(W) = \{X \succeq 0 \mid \mathrm{Span}\,X \subseteq \ker W\}$ and $\mathrm{rank}\,X \le \dim\ker W$, limiting flow from $X_0^\varepsilon = \varepsilon I_d$, Frobenius matrix-factorization gradient and ODE, factor-$4$ isotropic scaling, and $d = 2$ non-equivalence. |
| `ProbabilitySimplex.lean` | Sec. 4.3 (`subsec:simplex`), App. C.3 (`lem:mirror-potential-simplex`, `lem:proof-support-function-simplex`) | Probability simplex $\Delta_d$ (bridged to Mathlib's `stdSimplex`), affine-constrained entropic potential, log-sum-exp conjugate and softmax gradient, max-coordinate support function and active-face convex-hull subdifferential, and near-$e_1$ limiting mirror flow. |
