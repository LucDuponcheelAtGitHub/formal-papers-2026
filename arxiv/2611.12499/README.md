# Dynamic Topological Completeness for $\mathbb{R}^2$ (`arXiv:2611.12499v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 2, Theorem, `DTLR2.tex` lines 118–145 (`arXiv:2611.12499v1`)**:
   The theorem states that if $\gamma : Z \subset X \to Y$ is continuous and open with
   $f_Y \gamma = \gamma f_X$ and $V_X = \gamma^{-1} V_Y$, then
   $\mathbf{x} \models_X \varphi \iff \gamma(\mathbf{x}) \models_Y \varphi$ for every
   $\mathbf{x} \in Z^\circ$. When $Z$ is not open and $f_X(Z^\circ) \not\subseteq Z^\circ$, $f_X$
   can send an interior point of $Z$ into $Z \setminus Z^\circ$, falsifying $\bigcirc \Box p$ at
   $\mathbf{x}$ even while $\gamma(\mathbf{x}) \models_Y \bigcirc \Box p$
   (`Papers.arxiv_2611_12499.bisimulation_nonopen_counterexample`, on $X = \mathbb{R}$,
   $Z = [0,1]$, $Y = \{*\}$, $f_X \equiv 0$). Requiring $f_X(Z^\circ) \subseteq Z^\circ$
   (automatic whenever $Z$ is open, as in Sections 3 and 6) yields the sharp amended statement
   (`Papers.arxiv_2611_12499.topological_bisimulation`,
   `Papers.arxiv_2611_12499.topological_bisimulation_isOpen`).

2. **Section 3, `(dns2)` and `Lemma \ref{old}`, `DTLR2.tex` lines 261–262 and 353–365 (`arXiv:2611.12499v1`)**:
   Definition `(dns2)` requires only $d({\bf x}, B) < \varepsilon$ (`IsEpsDense`), whereas the proof
   of `Lemma \ref{old}` (line 360) requires $B \subseteq B_\varepsilon({\bf x})$
   (`IsStrongEpsDense`). With only $d({\bf x}, B) < \varepsilon$, a dense sequence can add small
   balls arbitrarily close to $B_{1/2}(0)$ from the outside while leaving $\dot\omega$ constant
   on $B_{1/2}(0)$, so $\dot\omega$ fails to be open
   (`Papers.arxiv_2611_12499.erratum_epsDense_not_open`). Requiring
   $B \subseteq B_\varepsilon({\bf x})$ (`IsStrongEpsDense`) yields the repaired `Lemma \ref{old}`
   (`Papers.arxiv_2611_12499.dotOmega_isOpenMap`).

3. **Section 5, `Lemma \ref{pinch}`, `DTLR2.tex` lines 520–524 (`arXiv:2611.12499v1`)**:
   The statement assumes only that $b_1$ has length less than $\varepsilon/3$ and that $f(B_0)$
   lies in a ball of radius $\varepsilon/3$, without localizing $b_1$ (or its attachment point on
   $b_0$) near that $\varepsilon/3$-ball. When $b_1$ attaches far along $b_0$ from $f(B_0)$ (for
   instance $f \equiv (0,0)$, $b_0 = [-1,11]\times\{0\}$, $b_1 = \{10\}\times[0,1/6]$,
   $\varepsilon = 1$), condition `(pin4)` forces $\hat f(B_1) = b_1 \setminus b_0$ and hence
   $\|\hat f - f\|_\infty \ge 1$ (`Papers.arxiv_2611_12499.erratum_pinch_distance`).
   Requiring $b_1$ and $f(B_0)$ to lie in a common open ball of radius $r$ (such as
   $r = \varepsilon/3$) yields the sharp repaired pinching lemma with
   $\sup_{x \in U} d(\hat f(x), f(x)) < 2r$ (`Papers.arxiv_2611_12499.exists_pinch`).

4. **Section 5, `Lemma \ref{commutes}`, `DTLR2.tex` lines 644–656 (`arXiv:2611.12499v1`)**:
   The statement assumes an embedding $\iota : \Phi^1 \hookrightarrow \Theta^1$ without requiring
   $\iota$ to be injective on $\Phi^1$. In Case 2 ($x \in \lim(\Theta^0)$), non-injective
   $\iota$ allows distinct branches $b_n \in \Phi^1$ to share the same target ball
   $\iota(b_n) = C$, so $f(x)$ can lie on the boundary $\partial C \setminus C$ outside every
   image ball while the descending balls in $\Theta^0$ all map to $C$, breaking
   $g(\dot\omega(x)) = \dot\omega(f(x))$ (`Papers.arxiv_2611_12499.erratum_commutes_noninj`).
   Assuming $\iota$ is injective on $\Phi^1$ (`Set.InjOn ι Φ₁.branches`)—which holds throughout
   Section 6—restores the proof (`Papers.arxiv_2611_12499.commutes`).

5. **Section 6, `(etm3)` and `Lemma \ref{next}`, `DTLR2.tex` lines 841–843 and 854–857 (`arXiv:2611.12499v1`)**:
   - Line 842 writes `(etm3)` with $f$ and $\tilde f$ swapped:
     $d(f({\bf x}), \partial\theta^{n+1}(f({\bf x}))) > (1-\varepsilon)\, d(\tilde f({\bf x}), \partial\theta^{n+1}(f({\bf x})))$.
     On a one-ball tree $\Theta = \{B_1(0)\}$, this inequality holds when $\tilde f({\bf x})$
     reaches the boundary $\partial B_1(0)$ (`Papers.arxiv_2611_12499.erratum_etm3_literal_escape`)
     and fails when $\tilde f({\bf x})$ moves strictly closer to the center
     (`Papers.arxiv_2611_12499.erratum_etm3_literal_inward`). Strengthening `(etm3)` to
     $d(\tilde f({\bf x}), f({\bf x})) < \varepsilon\, d(f({\bf x}), \partial\theta^{n+1}(f({\bf x})))$
     (`IsEpsExtension.etm3`) implies the intended lower bound
     (`Papers.arxiv_2611_12499.IsEpsExtension.distToBoundary_gt`) and composes under
     `Papers.arxiv_2611_12499.IsEpsExtension.trans`.
   - Lines 854–857 reverse the direction of the extension, stating that
     $(\Theta^N, f, \Phi^{N+1}, \Theta^{N+1})$ is an $\varepsilon$-extension of
     $(\tilde\Theta^N, \tilde f, \tilde\Phi^{N+1}, \tilde\Theta^{N+1})$; whenever
     $\tilde\Theta^N \setminus \Theta^N \neq \emptyset$, the required inclusion
     $\Theta^N \supseteq \tilde\Theta^N$ fails (`Papers.arxiv_2611_12499.erratum_next_direction`).
     The repaired extension direction is formalized in
     `Papers.arxiv_2611_12499.exists_epsExtension`.

6. **Section 6, Base Segment Choice, `DTLR2.tex` lines 1107–1153 (`arXiv:2611.12499v1`)**:
   The construction defines $\Theta^{n,0} = \{B_1((3n, 0))\}$ and
   $\mathrm{root}(\Phi^{n,0}) = \{(x, 0) \in \mathbb{R}^2 : 3n - 1 \le x \le 3n\}$. Its left
   endpoint $(3n - 1, 0)$ lies on the boundary $\partial B_1((3n, 0))$ rather than inside the open
   ball $B_1((3n, 0))$, violating $\mathrm{im}(\Phi^{n,0}) \subseteq \mathrm{dom}(\Theta^{n,0})$
   (`Papers.arxiv_2611_12499.baseSeg_source_endpoint_not_mem_baseBall`). Scaling the segment
   to $[3n - 1/2, 3n] \times \{0\}$ and replacing $\|{\bf x} - (3n, 0)\|$ by
   $\frac{1}{2}\|{\bf x} - (3n, 0)\|$ in $f^0$ places $\mathrm{im}(\Phi^{n,0})$ strictly inside
   $B_1((3n, 0))$ (used via the private `baseDynamicSequence` helper inside
   `Papers.arxiv_2611_12499.dtl_locallyFinite_satisfiable_plane`).

## Source & Attribution

- **Title**: *Dynamic Topological Completeness for $\mathbb R^2$*
- **Author(s)**: David Fernández-Duque
- **Copyright**: Copyright © 2026 David Fernández-Duque (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2611.12499 (`arXiv:2611.12499v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All theorems, lemmas, definitions, and Case-1 sharp repairs from the source paper are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **$\mathrm{DTL}_1$ Locally Finite Kripke Completeness (`Theorem \ref{aleks}`)**:
  `dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable` is proved unconditionally in
  `Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopologicalCompleteness` and recalled in
  `Papers.arxiv_2611_12499.MainTheorems`.
- **Main Theorem & $\mathrm{DTL}_0$ / $\mathrm{DTL}_1$ Completeness for $\mathbb{R}^2$**:
  `dtl_locallyFinite_satisfiable_plane`, `dtl_locallyFinite_kripke_complete_plane`,
  `dtlO_topValidOn_plane_iff_provable`, `dtlO_topSatisfiableOn_plane_iff`,
  `dtl1_topSatisfiableOn_plane_iff`, and `dtl1_topValidOn_plane_iff` are all proved
  unconditionally.
- **Incompleteness of Full $\mathbf{DTL}$**: Both validity on every locally connected topological
  space (in particular `EuclideanSpace ℝ (Fin 2)`) and falsification on
  $(\{0\} \cup \{1/(n+1) : n \in \mathbb{N}\}) \times \mathbb{N}$ are proved unconditionally
  (`dtl_incomplete_for_plane`).

## Section-to-Module Mapping

| Source Section | Content | Module(s) |
|---|---|---|
| Section 1 | Locally finite dynamic Kripke completeness for $\mathrm{DTL}_1$ (`dtl1_topSatisfiable_iff_locallyFiniteKripkeSatisfiable`) | `Papers.arxiv_2611_12499.Prerequisites.Logic.Modal.DynamicTopologicalCompleteness`, `MainTheorems` |
| Section 2 | Topological bisimulation (`topological_bisimulation`, `topological_bisimulation_isOpen`) | `Papers.arxiv_2611_12499.Bisimulation` |
| Section 3 | Open ball trees, $\varepsilon$-grids, $\varepsilon$-refinements, $\mathbf{S4}$ completeness for $\mathbb{R}^2$ | `OpenBallTrees`, `EpsGrid`, `OpenBallRefinement` |
| Section 4 | Stratified dynamic Kripke models and commuting limit maps (`stratification_theorem`) | `DynamicKripke` |
| Section 5 | Axis-aligned segment trees, tree maps, embeddings, and `g ∘ \dot\omega = \dot\omega ∘ f` | `SegmentTrees`, `TreeEmbeddings`, `TreeCommutativity` |
| Section 6 (–) | Dynamic sequences, extendible refinements, layered extensions, partial/limit sequences | `DynamicSequences`, `DynamicExtensions`, `Refinement`, `LayeredExtensions`, `SequenceLimits`, `LimitConstruction` |
| Section 6 (Main Theorem & Corollary) | Locally finite Kripke completeness for $\mathbb{R}^2$, $\mathrm{DTL}_0$ and $\mathrm{DTL}_1$ corollaries | `MainTheorems` |
| Section 7 | Locally-connectedness formula and locally disconnected countermodel | `Bisimulation`, `MainTheorems` |
