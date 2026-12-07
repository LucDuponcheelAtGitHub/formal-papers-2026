# Shadowing and Inverse Shadowing in Spaces Retractable onto Graphs (`arXiv:2608.28845v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All formalizable theorem statements in Jonathan Meddaugh and Elyssa Stephens, *"Shadowing and inverse shadowing in spaces retractable onto graphs"* (`Genericity_of_Shadowing_2-UpdatedforArxive.tex`, `arXiv:2608.28845v2`), including Theorem 3.1 (`biShadowing_isGeneric`), hold unconditionally as stated. Two intermediate proof steps in Section 3 of the compiled preprint do not hold as written and are replaced by repaired arguments in our formalization; explicit counterexamples on the genuine connected graphoid `unitInterval` and amended lemmas are mechanized in [Errata.lean](Papers/arxiv_2608_28845/Errata.lean).

---

### 1. Closure Separation of Cover Images (Section 3, Line 295)

#### Compiled Source Statement
In the proof of Theorem 3.1 in `Genericity_of_Shadowing_2-UpdatedforArxive.tex` (`arXiv:2608.28845v2`, Section 3, line 295), to establish property (iii) ($\overline{g(U_i)} \cap \overline{U_j} = \emptyset$ whenever $j \notin \phi_g(i)$), the proof argues by contrapositive from $g(U_i) \cap U_j = \emptyset$:
> *"Suppose $x \in \overline{g(U_i)} \cap \overline{U_j}$. Then there is a sequence $g(z_n) \to x$ in $g(U_i)$ and a sequence $y_n \to x$ in $U_j$. Let $\beta = \mathrm{diam}(U_j)$. Find $N$ such that $n \ge N$ implies $d(g(x_n), x),\; d(y_n, x) < \beta/3$. Then $d(y_N, g(x_N)) < \beta$, so $g(x_N) \in U_j$. Therefore, $g(U_i) \cap U_j \neq \emptyset$, so $j \in \phi_g(i)$."*

#### Note
1. The implication $y_N \in U_j \wedge d(y_N, g(x_N)) < \mathrm{diam}(U_j) \implies g(x_N) \in U_j$ does not hold in general metric spaces, because $U_j$ need not contain the open ball of radius $\mathrm{diam}(U_j)$ around $y_N$.
2. More broadly, $g(U_i) \cap U_j = \emptyset$ ($j \notin \phi_g(i)$) does not imply $\overline{g(U_i)} \cap \overline{U_j} = \emptyset$ even when $\mathcal{U}$ is a taut no-three-cycle open cover and $g \in C(X, X)$.
3. On $X = [0, 1]$ (`unitInterval`, which satisfies `Metric.isConnectedGraphoid_unitInterval`), take the taut no-three-cycle open cover $U_0 = [0, 1/2)$, $U_1 = (1/4, 3/4)$, $U_2 = (3/5, 1]$, and $g(t) = \min(1, \frac{6}{5}t) \in C([0, 1], [0, 1])$. Then $\mathcal{U}$ is taut ($\overline{U_0} \cap \overline{U_2} = \emptyset$ and the adjacent closures meet inside $U_0 \cap U_1$ and $U_1 \cap U_2$, with nonempty cores $0, 11/20, 1$) and has no three-cycles, while $g(U_0) = [0, 3/5)$ is disjoint from $U_2$ (so $2 \notin \phi_{\mathcal{U}, g}(0)$). Yet for $y = 4/5 \in U_2$ and $x = 5/12 \in U_0$, we have $g(x) = 1/2 \notin U_2$ and $d(y, g(x)) = 3/10 < 2/5 = \mathrm{diam}(U_2)$, and $3/5 \in \overline{g(U_0)} \cap \overline{U_2} \neq \emptyset$. (Line 295 also switches notation from $z_n$ to $x_n$ and reuses $\beta$ locally for $\mathrm{diam}(U_j)$.)

#### Mechanized Counterexample & Repair
- **Counterexample**: `Papers.arxiv_2608_28845.erratum_closure_disjoint_counterexample` in [Errata.lean](Papers/arxiv_2608_28845/Errata.lean).
- **Formalized statement**: `Papers.arxiv_2608_28845.closure_disjoint_of_subset_separated` in [Errata.lean](Papers/arxiv_2608_28845/Errata.lean) (used in [Perturbation.lean](Papers/arxiv_2608_28845/Perturbation.lean)). Rather than deducing $\overline{g(U_i)} \cap \overline{U_j} = \emptyset$ from $g(U_i) \cap U_j = \emptyset$ alone, the constructed map satisfies $g(U_i) \subseteq G_i$ where $G_i$ is built inside the complement of $\bigcup_{l \notin \phi(i)} \overline{U_l}$ with $\overline{G_i} \cap \overline{U_j} = \emptyset$ for every $j \notin \phi(i) = \phi_g(i)$.

---

### 2. Continuous-Step $\delta$-Methods and Same-Point Orbit Comparison (Section 3, Lines 328–331)

#### Compiled Source Statement
In the second half of the proof of Theorem 3.1 in `Genericity_of_Shadowing_2-UpdatedforArxive.tex` (`arXiv:2608.28845v2`, Section 3, lines 328–331), for $h \in B_\beta(g)$ and $\chi \in \mathcal{T}_{S, h, \delta}$, the proof writes:
> *"Let $\chi \in \mathcal{T}_{S,h,\delta}$ be a $\delta$-method for $h$. Let $\psi_i \in C(X)$ be a sequence in $C(X)$ such that for all $i \in \omega$, $\rho(h, \psi_i) < \delta$ and $\chi(z)_{i+1} = \psi_i(\chi(z)_i)$ for all $z \in X$. Let $\psi_{-1} = \mathrm{id}_X$. Now let $\langle x_i \rangle_{i \in \omega}$ be a $\delta$-pseudo-orbit for $h$. By our previous claim, we have there exists $x \in X$ such that $h^i(x) \in U_{j_i}$ for all $i \in \omega$, so $h$ has the shadowing property. Let $\chi(x) = \langle (\psi_{i-1} \circ \psi_{i-2} \circ \cdots \circ \psi_{-1})(x) \rangle_{i \in \omega}$ be a $\delta$-pseudo-orbit produced by $\chi$. Then $d(\chi(x)_i, x_i) \le d(x_i, h^i(x)) + d(h^i(x), (\psi_{i-1} \circ \cdots \circ \psi_{-1})(x)) < \varepsilon/3 + \delta < \varepsilon$, so $h$ has $\mathcal{T}_S$-inverse shadowing and, hence, $\mathcal{T}_S$-bi-shadowing."*

#### Note
1. **Supremum-metric bound on $\psi_i$**: By definition of $\mathcal{T}_S$ (line 146), a $\delta$-method $\chi \in \mathcal{T}_{S, h, \delta}$ satisfies $d(h(\chi(z)_i), \chi(z)_{i+1}) < \delta$ for all $z \in X$ and $i \in \omega$. For $i \ge 1$, the points $\chi(z)_i$ need not exhaust $X$, so a generating map $\psi_i \in C(X)$ need not satisfy $\rho(h, \psi_i) = \sup_{w \in X} d(h(w), \psi_i(w)) < \delta$. On $X = [0, 1]$ with $h \equiv 0$, $\delta = 1/4$, $\psi_0 \equiv 0$, and $\psi_1 = \mathrm{id}_{[0, 1]}$, we have $\chi \in \mathcal{T}_{S, h, \delta}$ while $\rho(h, \psi_1) = 1 \not< 1/4$.
2. **Accumulation of errors at the same initial point $x$**: Even when $\rho(h, \psi_i) < \delta$ holds for every $i \in \omega$, one-step errors compound across iterates, so $d(h^i(x), \chi(x)_i) < \delta$ and $d(\chi(x)_i, x_i) < \varepsilon$ need not hold at the same initial point $x$. On $X = [0, 1]$ with $h(t) = \min(1, \max(0, 2t - 1/2))$, $\varepsilon = 1/4$, $\delta = 1/6$, and $\psi_i(t) = \min(1, \max(0, 2t - 3/8))$, we have $\rho(h, \psi_i) \le 1/8 < \delta$ for all $i \in \omega$. For the fixed point $x = 1/2$ ($h^i(x) = 1/2$ for all $i$), we obtain $\chi(x)_3 = 1$, so $d(h^3(x), \chi(x)_3) = 1/2 \not< \delta$ and $d(\chi(x)_3, h^3(x)) = 1/2 \not< \varepsilon$; instead, the distinct initial point $y = 3/8$ produces $\chi(y)_i = 3/8$ for all $i \in \omega$, which $\varepsilon$-shadows the orbit of $x$.
3. **Quantifier direction in inverse shadowing**: To verify $1/n$-inverse shadowing for $h$ at a true orbit $\langle h^i(x) \rangle_{i \in \omega}$ under $\chi \in \mathcal{T}_{S, h, \delta}$, one must find a (generally distinct) initial point $y \in X$ such that $\chi(y)$ $(1/n)$-shadows $\langle h^i(x) \rangle_{i \in \omega}$.

#### Mechanized Counterexamples & Repair
- **Counterexamples**: `Papers.arxiv_2608_28845.erratum_tS_method_sup_dist_counterexample` and `Papers.arxiv_2608_28845.erratum_tS_method_same_point_counterexample` in [Errata.lean](Papers/arxiv_2608_28845/Errata.lean).
- **Formalized statement**: `Papers.arxiv_2608_28845.tS_method_step_dist_lt_of_ball` in [Errata.lean](Papers/arxiv_2608_28845/Errata.lean) together with `Papers.arxiv_2608_28845.exists_mem_itinerary_of_perturbation` and `Papers.arxiv_2608_28845.inverseShadowingWithSet_ball_subset` in [ItineraryShadowing.lean](Papers/arxiv_2608_28845/ItineraryShadowing.lean). Taking $h \in B_{\beta/2}(g)$ and $\delta = \beta/2$, any $\chi \in \mathcal{T}_{S, h, \beta/2}$ generates a sequence of continuous maps $\Phi_m(\tau) = \chi(\iota_0(\tau))_m$ satisfying $d(\Phi_{m+1}(\tau), g(\Phi_m(\tau))) < \beta$ pointwise on $[0, 1]$ without requiring $\rho(h, \psi_m) < \delta$. Choosing an itinerary $(j_m)_{m \in \omega}$ with $h^m(x) \in U_{j_m}$ and applying the continuous-sequence itinerary realization theorem produces a parameter $\tau_\infty \in [0, 1]$ and initial point $y = \iota_0(\tau_\infty)$ with $\chi(y)_m \in U_{j_m}$ for all $m \in \omega$, whence $d(\chi(y)_m, h^m(x)) < 1/n$.

## Source & Attribution

- **Title**: *Shadowing and inverse shadowing in spaces retractable onto graphs*
- **Author(s)**: Jonathan Meddaugh, Elyssa Stephens
- **Copyright**: Copyright © 2026 Jonathan Meddaugh, Elyssa Stephens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.28845 (`arXiv:2608.28845v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the results of Meddaugh and Stephens (*Shadowing and inverse shadowing in spaces retractable onto graphs*, `arXiv:2608.28845v2`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

A compact metric space $X$ is a *connected graphoid* (`Metric.IsConnectedGraphoid X`) if $X$ is connected and for every $\varepsilon > 0$ there exist a topological graph $G \subseteq X$ (`TopologicalSpace.IsTopologicalGraph G`) and a continuous retraction $r : X \to G$ whose point fibers have diameter $< \varepsilon$ (`Metric.IsEpsilonRetraction G r ε`). Equipping the continuous self-map space $C(X, X)$ with the uniform convergence metric, the main theorem establishes that $\mathcal{T}_S$-bi-shadowing—the conjunction of ordinary shadowing and inverse shadowing with respect to the continuous-step method class $\mathcal{T}_S$ (`Dynamics.tSClass`)—is generic (contains a dense $G_\delta$ subset) in $C(X, X)$ for every connected graphoid $X$.

## Scope

- **Formalized results**: Every formalizable compiled definition, lemma, and theorem in `Genericity_of_Shadowing_2-UpdatedforArxive.tex` (`arXiv:2608.28845v2`, Sections 2–3) is formalized unconditionally under standard Lean axioms:
  - Cover patterns $\phi_{\mathcal{U}, f}$ (`Papers.arxiv_2608_28845.coverPattern`) and the retraction approximation lemma (`Papers.arxiv_2608_28845.graphoidApproximationLemma`).
  - Construction of arbitrarily small continuous perturbations $g \in C(X, X)$ with stable cover patterns, separated graph pieces, and pairwise-disjoint free-arc transition neighborhoods (`Papers.arxiv_2608_28845.exists_biShadowing_perturbation_cover`).
  - Continuous-sequence itinerary realization via nested closed real intervals (`Papers.arxiv_2608_28845.exists_mem_itinerary_of_perturbation`) and open-ball inclusions into $\mathcal{P}_n(X)$ and $\mathcal{Z}_n(X)$ (`shadowingWithSet_ball_subset`, `inverseShadowingWithSet_ball_subset`).
  - Genericity of $\mathcal{T}_S$-bi-shadowing, ordinary shadowing, and $\mathcal{T}_S$-inverse shadowing in $C(X, X)$ for every connected graphoid $X$ (`biShadowing_isGeneric`, `shadowing_isGeneric`, `inverseShadowing_isGeneric`), along with a concrete instantiation on `unitInterval` (`biShadowing_isGeneric_unitInterval`).
- **Open questions**: Section 4 of the preprint poses three open questions regarding genericity in spaces of surjections $\mathcal{S}(X)$, spaces of homeomorphisms $\mathcal{H}(X)$, and general classes of $\delta$-methods $\mathcal{Q}$; as open questions rather than claimed theorems, they are outside the theorem inventory.

## Section-to-Module Mapping

| Preprint Location (`arXiv:2608.28845v2`) | Lean Module | Key Declarations |
|---|---|---|
| Section 2 (Shadowing, $\mathcal{T}_S$-inverse shadowing, genericity) | `PaperLib.Dynamics.InverseShadowing.Defs`, `PaperLib.Dynamics.InverseShadowing.Basic` | `Dynamics.IsDeltaMethod`, `Dynamics.tSClass`, `Dynamics.HasBiShadowing`, `Dynamics.biShadowingSet`, `Dynamics.IsGenericSubset` |
| Section 2 (Topological graphs, taut covers, free arcs) | `PaperLib.Topology.Connected.TopologicalGraph`, `PaperLib.Topology.Connected.TautCover` | `TopologicalSpace.IsTopologicalGraph`, `TopologicalSpace.IsTautCover`, `TopologicalSpace.IsNoThreeCycleCover`, `TopologicalSpace.IsTopologicalGraph.exists_taut_open_cover`, `TopologicalSpace.IsTopologicalGraph.exists_pairwiseDisjoint_freeArcs` |
| Section 2 ($\varepsilon$-retractions, graphoids, Lemma 2.1) | `PaperLib.Topology.Connected.Graphoid`, `Papers/arxiv_2608_28845/Defs.lean` | `Metric.IsEpsilonRetraction`, `Metric.IsConnectedGraphoid`, `Papers.arxiv_2608_28845.graphoidApproximationLemma` |
| Section 2 (Definition 2.2: pattern $\phi_{\mathcal{U}, f}$) | `Papers/arxiv_2608_28845/Defs.lean` | `Papers.arxiv_2608_28845.coverPattern`, `Papers.arxiv_2608_28845.mem_coverPattern_iff` |
| Section 3 (Connected thickenings, arc bridges, piecewise gluing) | `Papers/arxiv_2608_28845/PerturbationHelpers.lean` | `Papers.arxiv_2608_28845.exists_open_connected_thickening`, `Papers.arxiv_2608_28845.exists_continuous_bridge`, `Papers.arxiv_2608_28845.foldPiecewise_step` |
| Section 3 (Separated graph pieces & free-arc transition paths) | `Papers/arxiv_2608_28845/GraphArcPaths.lean` | `Papers.arxiv_2608_28845.exists_graph_piece_open_connected`, `Papers.arxiv_2608_28845.exists_arc_path_for_index` |
| Section 3 (Perturbation $g$, cover separation, open ball $B_\beta(g)$) | `Papers/arxiv_2608_28845/Perturbation.lean` | `Papers.arxiv_2608_28845.exists_biShadowing_perturbation_cover` |
| Section 3 (Itinerary realization & Baire category proof) | `Papers/arxiv_2608_28845/ItineraryShadowing.lean` | `Papers.arxiv_2608_28845.exists_mem_itinerary_of_perturbation`, `Papers.arxiv_2608_28845.isGenericSubset_biShadowingSet_of_perturbation` |
| Section 3 (Theorem 3.1) | `Papers/arxiv_2608_28845/Main.lean`, `Papers/arxiv_2608_28845.lean` | `Papers.arxiv_2608_28845.biShadowing_isGeneric`, `Papers.arxiv_2608_28845.shadowing_isGeneric`, `Papers.arxiv_2608_28845.inverseShadowing_isGeneric` |
| Section 3 (Proof-step counterexamples & repairs) | `Papers/arxiv_2608_28845/Errata.lean` | `Papers.arxiv_2608_28845.erratum_closure_disjoint_counterexample`, `Papers.arxiv_2608_28845.erratum_tS_method_same_point_counterexample` |

## Proof-Step Notes

Two intermediate proof steps in Section 3 of `arXiv:2608.28845v2` (at lines 295 and 328–331 of the compiled LaTeX source) do not hold as written for general continuous maps or $\delta$-methods. The main theorem (`biShadowing_isGeneric`) nonetheless holds unconditionally as stated; see `## Formalization Notes` and [Errata.lean](Papers/arxiv_2608_28845/Errata.lean) for explicit counterexamples on `unitInterval` and the repaired arguments used in the formalization.
