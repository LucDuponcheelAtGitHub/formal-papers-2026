# Some Topological Properties and bi-Lipschitz Equivalence of Graph-Directed Attractors (`arXiv:2605.19097v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of every mathematical definition, remark, lemma, proposition, and theorem in `main.tex` (`arXiv:2605.19097v2`), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom or external axioms.

## Formalization Notes

The notes below record three statement discrepancies in the compiled LaTeX source `main.tex` of Subhash Chandra, *"Some topological properties and bi-Lipschitz equivalence of graph-directed attractors"*, `arXiv:2605.19097` (`v1`, submitted `2026-05-31`, https://arxiv.org/abs/2605.19097), together with the minimal mathematical repairs used in the formalization and concrete counterexamples verified in `Papers/arxiv_2605_19097/Counterexamples.lean` under standard Lean axioms.

**Numbering note:** In `main.tex`, both `Remark 1.1` and `Remark 2.6` share the `theorem` counter (`\newtheorem{remark}[theorem]{Remark}`), while `Proposition 2.1` is typeset as bold text without incrementing the counter. Consequently, the compiled theorem/lemma numbers in `main.tex` are **Lemma 1.2**, **Lemma 1.3**, **Lemma 1.4**, and **Theorem 2.7**, whereas the corresponding Lean declaration names (`lemma_1_1_a`, `lemma_1_1_b`, `lemma_1_2`, `lemma_1_3`, and `theorem_2_6`) carry a `-1` index shift relative to the compiled LaTeX numbering.

---

### 1. Lemma 1.3 (`main.tex` lines 248–287): Bi-Lipschitz Assumption on Edge Maps

#### Source Statement and Proof Step
Lemma 1.3 states that for a strongly connected graph-directed iterated function system (GDIFS) $\mathcal{S} = (G(V, E), (S_e)_{e \in E})$ on $\mathbb{R}^d$ with attractor $(A_1, \dots, A_n)$, one has $\dim_{\mathrm{H}}(A_i) = \dim_{\mathrm{H}}(A_j)$ for all $i, j \in V$, assuming only that each $S_e$ is a contraction. However, lines 270 and 276 of the proof invoke positive lower Lipschitz bounds $\mathrm{Lip}^-(S_e) > 0$ (via Lemma 1.2(b), cited as "Lemma 1.1, b)" in the source proof) to conclude $\dim_{\mathrm{H}}(S_w(A_j)) = \dim_{\mathrm{H}}(A_j)$ along an admissible path $w$ from $i$ to $j$.

#### Counterexample on Genuine Carriers
Without lower Lipschitz bounds on the edge contractions, a strongly connected GDIFS can collapse dimension along directed edges:
- **`Papers.arxiv_2605_19097.lemma12Counterexample`** and **`Papers.arxiv_2605_19097.lemma_1_2_counterexample`** (`Papers/arxiv_2605_19097/Counterexamples.lean`): a strongly connected two-vertex planar GDIFS on $\mathbb{R}^2$ whose vertex-$0$ self-similar contractions generate the unit square $A_0 = [0, 1]^2$ ($\dim_{\mathrm{H}}(A_0) = 2$), whose edge $0 \to 1$ acts by $(x, y) \mapsto (x/2, y/2)$, and whose edge $1 \to 0$ acts by the rank-$1$ contraction $(x, y) \mapsto (x/2, 0)$, yielding $A_1 = [0, 1/2] \times \{0\}$ ($\dim_{\mathrm{H}}(A_1) \le 1$) and $\dim_{\mathrm{H}}(A_0) \neq \dim_{\mathrm{H}}(A_1)$.

#### Formalization
`Papers.arxiv_2605_19097.lemma_1_2` (`Papers/arxiv_2605_19097/Basic.lean`) formalizes compiled Lemma 1.3 and adds the bi-Lipschitz hypothesis `𝒢.IsBiLipschitzGDIFS` implicitly used in lines 270–276 of the proof, together with the standing `IsStronglyConnected` assumption from `main.tex` line 178.

---

### 2. Theorem 2.1 (`main.tex` lines 292, 383–421): Boundary-Pinched Holes (`HasHole` vs. `HasInteriorHole`) and Boundary Connectedness Across Vertices

#### Source Statement and Proof Step
On `main.tex` line 292, a planar set $X \subset \mathbb{R}^2$ is defined to have a *hole* (`HasHole X`) if there exists a Jordan curve $J \subset X$ such that $J^0 \cap X = \emptyset$. Theorem 2.1 considers a planar GDIFS $\mathcal{S}$ on $\mathbb{R}^2$ satisfying OSC with injective contractions $S_e$ and connected attractor components $A_i$ ($i \in V$).
- In part (i), assuming $\exists i \in V$ with $A_i^\circ \neq \emptyset$, lines 395–419 assume toward a contradiction that each nonempty-interior component admits a Jordan curve $J_k \subset A_k^\circ$ whose interior $\mathcal{O}_k$ is not contained in $A_k$, constructing a nested chain of cylinder interiors inside a ball $B[z, \epsilon] \subseteq A_i^\circ$. This argument establishes `¬ HasInteriorHole (A_i)` for some $i \in V$, not `¬ HasHole (A_i)`: a boundary-pinched hole bounded by a Jordan curve $J \subset A_i$ that touches $\partial A_i$ rather than lying in $A_i^\circ$ is not ruled out by the hypotheses of Theorem 2.1(i), even for a strongly connected 1-vertex self-similar planar GDIFS.
- Part (ii) (line 390) asserts *"The boundary $\partial A_i$ of $A_i$ is connected"* without restricting $i$ to a hole-free component, while line 420 of its proof begins *"From the part (i), $A_i^\circ$ has no hole"*. In a multi-vertex GDIFS ($|V| \ge 2$), one vertex $A_1$ can be hole-free with connected boundary while another vertex $A_0$ surrounds a genuine interior hole and therefore has a disconnected boundary.

#### Counterexamples on Genuine Carriers
- **`Papers.arxiv_2605_19097.theorem21HoleCounterexample`**, **`Papers.arxiv_2605_19097.pinchedTile`**, and **`Papers.arxiv_2605_19097.theorem_2_1_i_counterexample`** (`Papers/arxiv_2605_19097/Counterexamples.lean`): a strongly connected one-vertex, 16-map planar self-similar GDIFS on $\mathbb{R}^2$ with similarity ratio $1/4$ (eight translations by $q \in S_8 = \{(0,0),(1,0),(0,1),(2,1),(0,2),(1,2),(0,3),(1,3)\}$ and eight composed with the reflection $(x, y) \mapsto (4 - x, y)$), satisfying bounded OSC via the union of open unit squares $U_0 = \bigcup_{q \in S_8} (q_1, q_1+1) \times (q_2, q_2+1)$. Its unique attractor $A_0 = L = \bigcup_{q \in S_8} [q_1, q_1+1] \times [q_2, q_2+1] \subseteq [0, 4]^2$ is connected and has nonempty interior, satisfies `¬ HasInteriorHole (A_0)`, yet satisfies `HasHole (A_0)` via the square boundary $J = \partial([1, 2]^2) \subseteq L$ enclosing the void $(1, 2)^2$ disjoint from $L$ (pinched along the vertical boundary $\{2\} \times [1, 2]$ and corners $(2, 1), (2, 2)$).
- **`Papers.arxiv_2605_19097.theorem21Counterexample`** and **`Papers.arxiv_2605_19097.theorem_2_1_ii_counterexample`** (`Papers/arxiv_2605_19097/Counterexamples.lean`): a strongly connected two-vertex planar GDIFS on $\mathbb{R}^2$ with injective contractions satisfying bounded OSC whose attractors are the punctured square frame $A_0 = [0, 1]^2 \setminus (1/3, 2/3)^2$ and the solid unit square $A_1 = [0, 1]^2$. Both $A_0$ and $A_1$ are compact, connected, and have nonempty interior; $A_1$ has no interior hole and $\partial A_1$ is connected, whereas $A_0$ has an interior hole (`HasInteriorHole (A_0)`) and $\partial A_0$ is disconnected (`¬ IsConnected (frontier (A_0))`), being the disjoint union of the outer boundary of $[0, 1]^2$ and the inner boundary of $[1/3, 2/3]^2$.

#### Formalization
In `Papers/arxiv_2605_19097/Separation.lean`:
- `theorem_2_1_i` proves that if $\exists i \in V,\; (A_i^\circ).\mathrm{Nonempty}$, then there exists $i \in V$ with $(A_i^\circ).\mathrm{Nonempty}$ and `¬ HasInteriorHole (A_i)`, matching the proof construction on lines 395–419 (`J ⊆ A_i^\circ`).
- `theorem_2_1_ii` proves that for any component $A_i$ satisfying `¬ HasInteriorHole (A_i)`, its boundary `frontier (A_i)` is connected (`IsConnected (frontier (A_i))`), following line 420 of the source proof via Whyburn's separation lemma (Lemma 1.4, formalized as `lemma_1_3`).
- `theorem_2_1_exists_connected_frontier` combines parts (i) and (ii) to conclude $\exists i \in V$ with $(A_i^\circ).\mathrm{Nonempty}$, `¬ HasInteriorHole (A_i)`, and `IsConnected (frontier (A_i))`.

---

### 3. Theorem 2.4 (`main.tex` lines 453–471): Injectivity of Target Edge Contractions

#### Source Statement and Proof Step
Theorem 2.4 considers two GDIFSs $\mathcal{S} = (G(V, E), (S_e)_{e \in E})$ and $\mathcal{T} = (G(V, E), (f_e)_{e \in E})$ on the same graph satisfying the Strong Separation Condition (SSC), where each $S_e$ is bi-Lipschitz ($l_e \|x - y\| \le \|S_e(x) - S_e(y)\| \le r_e \|x - y\|$ with $l_e, r_e \in (0, 1)$) and each $f_e$ is Lipschitz ($\|f_e(x) - f_e(y)\| \le l'_e \|x - y\|$ with $l'_e \in (0, 1)$ and $l'_e \le l_e$). It asserts that for every $i \in V$ there exists a Lipschitz bijection $\Phi : A_i \to B_i$. In line 462, the proof invokes uniqueness/bijectivity of symbolic coding for $\mathcal{T}$, which requires injectivity of each edge map $f_e$ on $B_{T(e)}$; without injectivity of $f_e$, distinct cylinders $f_e(B_{T(e)})$ can be disjoint singletons, satisfying SSC while collapsing $B_i$ to a finite set.

#### Counterexample on Genuine Carriers
- **`Papers.arxiv_2605_19097.theorem24SourceGDIFS`**, **`Papers.arxiv_2605_19097.theorem24TargetGDIFS`**, and **`Papers.arxiv_2605_19097.theorem_2_4_counterexample`** (`Papers/arxiv_2605_19097/Counterexamples.lean`): on the strongly connected one-vertex, two-edge graph, let $\mathcal{S}$ be the middle-thirds Cantor system $S_0(x) = x/3$, $S_1(x) = x/3 + 2/3$ on $\mathbb{R}^1$ ($l_e = r_e = 1/3$) and let $\mathcal{T}$ have constant maps $f_0(x) = 0$, $f_1(x) = 1$ ($l'_e = 1/3 \le l_e$). Both systems satisfy SSC, yet $A_0$ is the uncountable Cantor set while $B_0 = \{0, 1\}$ has cardinality $2$, so `IsEmpty (A_0 ≃ B_0)`.

#### Formalization
`Papers.arxiv_2605_19097.theorem_2_4` (`Papers/arxiv_2605_19097/BiLipschitz.lean`) adds the minimal injectivity hypothesis `∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e))` required for bijectivity of symbolic coding on $\mathcal{T}$.

## Source & Attribution

- **Title**: *Some topological properties and bi-Lipschitz equivalence of graph-directed attractors*
- **Author(s)**: Subhash Chandra
- **Copyright**: Copyright © 2026 Subhash Chandra (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19097 (`arXiv:2605.19097`, initial submission `arXiv:2605.19097v2` dated `2026-05-31`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Mathematical Scope

- **Canonical Carriers**: Graph-directed attractors are formalized on `EuclideanSpace ℝ (Fin d)` via `Dynamics.IsMetricGraphDirected` (`PaperLib.Dynamics.IteratedFunctionSystem.MetricGraphDirected`), Hausdorff dimension via Mathlib's `dimH`, upper and lower Minkowski/box dimensions via `Metric.upperBoxDim` and `Metric.lowerBoxDim` (`PaperLib.Topology.MetricSpace.{BoxDimension,LowerBoxDimension}`), upper and lower Lipschitz constants via `Metric.lipschitzSeminorm` and `Metric.lowerLipschitzConst` (`PaperLib.Topology.MetricSpace.{LipschitzSeminorm,LipschitzDistortion}`), and planar Jordan curves and Jordan domains via `TauCeti.IsJordanCurve`, `TauCeti.JordanSeparates`, and `TauCeti.jordanInside`.
- **Statement Discrepancies**: Three statement discrepancies in `arXiv:2605.19097v2` (in Lemma 1.3, Theorem 2.1(i)–(ii), and Theorem 2.4) are repaired with the minimal hypotheses/conclusions matching the author's proofs, accompanied by concrete counterexamples on genuine carriers in `Papers/arxiv_2605_19097/Counterexamples.lean`; see `## Formalization Notes` for details.

---

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2605_19097/Basic.lean` | `GraphDirectedIFS`, attractor Eq. (1.1), strong connectivity, symbolic coding (`InfiniteGDPath`, `codingLimit`), SSC, OSC, `SSC → OSC`, BDP, planar holes (`HasHole`, `HasInteriorHole`), Remark 1.1, Lemma 1.2 (`lemma_1_1_a`, `lemma_1_1_b`), and amended Lemma 1.3 (`lemma_1_2`) |
| `Papers/arxiv_2605_19097/Separation.lean` | Lemma 1.4 (Whyburn's Planar Separation Theorem, `lemma_1_3`), Proposition 2.1, Theorem 2.1(i) & amended Theorem 2.1(ii), and concrete planar unit-square witness |
| `Papers/arxiv_2605_19097/Dimension.lean` | Trivial-component locus $\Theta(A_i)$, Theorem 2.2 (density and upper/lower box dimension of $A_i \setminus \Theta(A_i)$), Theorem 2.3 ($\dim_{\mathrm{H}}(A_i \cap U_i) = \dim_{\mathrm{H}}(A_i)$), and concrete two-vertex interval witness |
| `Papers/arxiv_2605_19097/BiLipschitz.lean` | `AreBiLipschitzEquiv`, SSC symbolic coding bijection (`codingEquivOfSSC`), amended Theorem 2.4, Theorem 2.5, and Remark 2.6 (the anisotropic planar contraction $S(x, y) = (x/2, y/3)$ fails BDP) |
| `Papers/arxiv_2605_19097/AttractorEquiv.lean` | Self-similarity union gluing under BDP, Theorem 2.7 (`theorem_2_6`; bi-Lipschitz equivalence of $A_i$ and $A_j$ under strong connectivity, SSC, and BDP), and concrete two-vertex Cantor witness |
| `Papers/arxiv_2605_19097/Counterexamples.lean` | Compiling counterexamples on genuine carriers for the statement discrepancies documented in `## Formalization Notes` |

---

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2605_19097`. Because Remark 1.1 and Remark 2.6 share the `theorem` counter in `main.tex`, the Lean declaration names for Lemma 1.2 (`lemma_1_1_a`, `lemma_1_1_b`), Lemma 1.3 (`lemma_1_2`), Lemma 1.4 (`lemma_1_3`), and Theorem 2.7 (`theorem_2_6`) are indexed one lower than their compiled LaTeX numbers.

| Source Item (`main.tex`) | Lean Declaration(s) | File |
|:--- |:--- |:--- |
| GDIFS & unique compact attractor, Eq. (1.1) (L118–132) | `GraphDirectedIFS`, `GraphDirectedIFS.existsUnique_attractor`, `GraphDirectedIFS.attractor`, `GraphDirectedIFS.attractor_eq`, `GraphDirectedIFS.gdSet` | `Basic.lean` |
| Remark 1.1 (L160–172) | `remark_1_1`, `remark_1_1_target` | `Basic.lean` |
| Strong connectivity & symbolic coding (L133–178) | `IsStronglyConnected`, `InfiniteGDPath`, `GraphDirectedIFS.codingLimit`, `GraphDirectedIFS.exists_infiniteGDPath_codingLimit_eq` | `Basic.lean` |
| SSC, OSC, and `SSC → OSC` (L180–191) | `GraphDirectedIFS.SatisfiesSSC`, `GraphDirectedIFS.SatisfiesOSC`, `GraphDirectedIFS.SatisfiesSSC.satisfiesOSC` | `Basic.lean` |
| Bi-Lipschitz GDIFS & BDP (L229–233) | `GraphDirectedIFS.IsBiLipschitzGDIFS`, `GraphDirectedIFS.SatisfiesBDP` | `Basic.lean` |
| Lemma 1.2(a)–(b) (L236–246) | `lemma_1_1_a`, `lemma_1_1_b` | `Basic.lean` |
| Lemma 1.3 (L248–287; see `## Formalization Notes` §1) | `lemma_1_2` (+ counterexample `lemma_1_2_counterexample`) | `Basic.lean`, `Counterexamples.lean` |
| Lemma 1.4 (L288–290, Whyburn's Separation Theorem) | `lemma_1_3` (via `PlanarSeparation.exists_isJordanCurve_separates_of_totallyDisconnected_inter`) | `Separation.lean` |
| Planar holes (L292, L395) | `HasHole`, `HasInteriorHole` | `Basic.lean` |
| Proposition 2.1 (L301–382) | `disjoint_image_interior_attractor_image_attractor`, `proposition_2_1` | `Separation.lean` |
| Theorem 2.1(i)–(ii) (L383–421; see `## Formalization Notes` §2) | `theorem_2_1_i`, `theorem_2_1_ii`, `theorem_2_1_exists_connected_frontier`, `theorem_2_1` (+ counterexamples `theorem_2_1_i_counterexample`, `theorem_2_1_ii_counterexample`) | `Separation.lean`, `Counterexamples.lean` |
| Theorem 2.2 (L422–435) | `trivialComponentUnion`, `nonTrivialComponentPoints`, `dense_nonTrivialComponentPoints`, `theorem_2_2`, `theorem_2_2_alt` | `Dimension.lean` |
| Theorem 2.3 (L439–451) | `GraphDirectedIFS.IsOSCOpenSets`, `theorem_2_3` | `Dimension.lean` |
| Theorem 2.4 (L453–471; see `## Formalization Notes` §3) | `codingEquivOfSSC`, `codingTransferEquiv`, `lipschitzWith_codingTransferEquiv`, `theorem_2_4` (+ counterexample `theorem_2_4_counterexample`) | `BiLipschitz.lean`, `Counterexamples.lean` |
| Theorem 2.5 (L473–516) | `theorem_2_5` | `BiLipschitz.lean` |
| Remark 2.6 (BDP failure, L519–564) | `anisotropicContraction`, `biLipschitzWith_anisotropicContraction`, `lipschitzSeminorm_iterate_anisotropicContraction`, `lowerLipschitzConst_iterate_anisotropicContraction`, `anisotropicGDIFS`, `isBiLipschitzGDIFS_anisotropicGDIFS`, `not_satisfiesBDP_anisotropicGDIFS` | `BiLipschitz.lean` |
| Theorem 2.7 (L566–605) | `areBiLipschitzEquiv_union_of_selfSimilarBDP`, `areBiLipschitzEquiv_biUnion_of_selfSimilarBDP`, `theorem_2_6` | `AttractorEquiv.lean` |
