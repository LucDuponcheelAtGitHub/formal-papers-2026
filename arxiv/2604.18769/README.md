# The Isoperimetric Problem in Regular Trees (`arXiv:2604.18769`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Marc Troyanov, *The Isoperimetric Problem in Regular Trees* (`arXiv:2604.18769v1`).

## Formalization Notes

The following local discrepancies were identified while formalizing Marc Troyanov, *The Isoperimetric Problem in Regular Trees* (`RegularTrees.tex`, `arXiv:2604.18769v1`). Each item is repairable, verified by a formal counterexample on a canonical `SimpleGraph.regularTree d` under standard Lean axioms, and paired with its sharp amended theorem.

### 1. Theorem 5.1, implication `(f) ⇒ (a)` (`RegularTrees.tex:948–961, 1006–1008`, `arXiv:2604.18769v1`)

- **Compiled statement**: For a domain $D \subset T_d$ with $|D| \ge 3$ and $d \ge 2$, condition `(f)` ("$D \setminus \partial D$ is connected") is stated to be equivalent to `(a)` ("$D$ is full").
- **Counterexample**: `Papers.arxiv_2604_18769.counterexample_thm5_1_f_implies_a` (in `Papers/arxiv_2604_18769/FullDomains.lean`). In `SimpleGraph.regularTree 3`, taking the 5-vertex domain $D = B(c, 1) \cup \{b\}$ obtained by attaching one leaf $b$ to a neighbor $a_1$ of $c$, we have $|D| = 5 \ge 3$ and connected interior $D \setminus \partial D = \{c\}$, while $a_1 \in R(D)$ has $\deg_D(a_1) = 2$ so $D$ is not full. (The converse `(a) ⇒ (f)` holds and is proved in `Papers.arxiv_2604_18769.IsFullDomain.connected_sdiff_innerBoundary`.)
- **Formalization**: Condition `(f')` strengthens `(f)` by requiring that $\partial D$ is an independent set (`T.IsIndepSet (T.innerBoundary D)`), proved equivalent to `(a)–(e)` and `(g)` in `Papers.arxiv_2604_18769.fullDomain_tfae` and `Papers.arxiv_2604_18769.isFullDomain_iff_connected_interior_and_isIndepSet`.

### 2. Corollary 5.3 at $d = 2, |D| = 1$ (`RegularTrees.tex:1054–1056`, `arXiv:2604.18769v1`)

- **Compiled statement**: "Let $D$ be a domain in $T_d$ such that $|D| \equiv 2 \pmod{d-1}$. Then $D$ is optimal if and only if $D$ is full."
- **Counterexample**: `Papers.arxiv_2604_18769.counterexample_cor5_3_d2_singleton` (in `Papers/arxiv_2604_18769/FullDomains.lean`). At $d = 2$ (permitted by the standing assumption $d \ge 2$), the singleton domain $D = \{v_0\}$ in `SimpleGraph.regularTree 2` satisfies $|D| = 1 \equiv 2 \pmod{1}$ and is optimal ($|\partial D| = 1 = I_2(1)$), yet $D$ is not full because full domains require $|D| \ge 2$ (`RegularTrees.tex:323`).
- **Formalization**: Requiring $|D| \ge 2$ (`Papers.arxiv_2604_18769.isOptimalDomain_iff_isFullDomain_of_modEq`) or $d \ge 3$ (`Papers.arxiv_2604_18769.isOptimalDomain_iff_isFullDomain_of_three_le_degree`, which automatically forces $|D| \ge 2$).

### 3. Definition 6.1, condition `(ii)` (`RegularTrees.tex:1064–1072`, `arXiv:2604.18769v1`)

- **Compiled statement**: Condition `(ii)` of Definition 6.1 (gluing domains $D_1, \dots, D_m$ at $p$) states only $\partial D_i \cap \partial D_j = \{p\}$ for $i \ne j$ (`RegularTrees.tex:1070`), followed immediately by the degree-sum identity $\deg_D(p) = \sum_{i=1}^m \deg_{D_i}(p)$ (Eq. (6.1), `RegularTrees.tex:1076`) and Proposition 6.3 (`RegularTrees.tex:1088–1097`).
- **Counterexample**: `Papers.arxiv_2604_18769.counterexample_literal_gluing` (in `Papers/arxiv_2604_18769/GluingAndExamples.lean`). In `SimpleGraph.regularTree 3`, taking $D_1 = B(c, 1)$ and $D_2 = \{c, p\}$ for a neighbor $p$ of $c$ satisfies $\partial D_1 \cap \partial D_2 = \{p\}$, yet $D_1 \cap D_2 = \{c, p\}$ and $D_1 \cup D_2 = D_1$, violating both Eq. (6.1) ($\deg_D(p) = 1 \ne 2 = \deg_{D_1}(p) + \deg_{D_2}(p)$) and Proposition 6.3 ($\tau(D) = 0 \ne 0 + 0 + 1$ with $p \in \partial D$).
- **Formalization**: Strengthening `(ii)` to $D_i \cap D_j = \{p\}$ for all $i \ne j$ (`Papers.arxiv_2604_18769.IsGluing`, matching the paper's informal description "we attach $m$ subtrees along the single common vertex $p$" at `RegularTrees.tex:1074`), under which Eq. (6.1), Proposition 6.3, Corollary 6.4, and Lemma 7.1 all hold.

### 4. Definition 7.10, condition `(ii)` (`RegularTrees.tex:1765–1788`, `arXiv:2604.18769v1`)

- **Compiled statement**: Definition 7.10 requires only $|\partial F_i| \ge \deg_{G^*}(b_i)$ for each full domain $F_i$ (`RegularTrees.tex:1779`).
- **Counterexample**: `Papers.arxiv_2604_18769.counterexample_literal_ARD` (in `Papers/arxiv_2604_18769/Reconstruction.lean`). In `SimpleGraph.regularTree 3`, taking the $\tau^* = 2$ alternating stem diagram `stemTau2_alt` ($b_1 - r_1 - b_2 - r_2 - b_3$, with $\deg_{G^*}(b_2) = 2$) and choosing a two-vertex full domain $F_2 = \{u, v\}$ satisfies $|\partial F_2| = 2 \ge 2 = \deg_{G^*}(b_2)$ and admits an injective map $g_2 : N_{G^*}(b_2) \to \partial F_2$, yet $F_2' = F_2 \setminus g_2(N_{G^*}(b_2)) = \emptyset$ and $B_2 = \omega(F_2') = \emptyset$. Consequently, $B_2$ is not a connected component of $G \setminus \omega(R)$ (counterexample to Lemma 7.12(d)), the two red vertices $r_1, r_2$ become adjacent in $G$, and the stem of the embedded domain $D \subset T_3$ is not isomorphic to $G^*$ (counterexample to Theorem 7.13(iii)).
- **Formalization**: Adding the sharp admissibility condition $|F_i| = 2 \implies \deg_{G^*}(b_i) \le 1$ (equivalently $F_i' \ne \emptyset$, which holds automatically whenever $|F_i| \ge 3$) in `Papers.arxiv_2604_18769.ReconstructionDatum`, under which Lemma 7.12 and both directions of Theorem 7.13 hold.
- **Proof-step note (`RegularTrees.tex:1851`)**: In the proof of Lemma 7.12, the intermediate remark that "$R$ is connected (as a subtree of $G^*$)" does not hold in general (for instance, $R = \{r_1, r_2\}$ is disconnected in `stemTau2_alt`). The lemma statement itself ("$G$ is connected") is true and is proved directly in `Papers.arxiv_2604_18769.ReconstructionDatum.reconGraph_connected` by lifting walks in the connected tree $G^*$.

## Source & Attribution

- **Title**: *The Isoperimetric Problem in Regular Trees*
- **Author(s)**: Marc Troyanov
- **Copyright**: Copyright © 2026 Marc Troyanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.18769v1 (`arXiv:2604.18769v1`, April 20, 2026); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, remarks, and figure examples in the compiled paper (`RegularTrees.tex`, 2,094 lines) are formalized and proved with zero `sorry`s solely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), on canonical `SimpleGraph` carriers from `Mathlib` and `PaperLib` (including the companion paper-independent leaf `PaperLib.Combinatorics.SimpleGraph.TreeOuterBoundary`).

Four minor local discrepancies in the compiled preprint (in Theorem 5.1 `(f) ⇒ (a)`, Corollary 5.3 at `d = 2, |D| = 1`, Definition 6.1 condition `(ii)`, and Definition 7.10 condition `(ii)`) are documented in `## Formalization Notes`, each accompanied by a formally verified counterexample on a canonical regular tree (`SimpleGraph.regularTree d`) and its sharp amended theorem.

## Module Map

- **`Papers/arxiv_2604_18769.lean`**: Umbrella module re-exporting all submodules below.
- **`Papers/arxiv_2604_18769/Basic.lean`** (Section 2): Domains (`IsDomain`), internal degrees (`degIn`), Euler characteristic (`eulerChar`), outer/inner/edge vertex boundaries (Lemma 2.1), finite tree embeddings into `T_d` (Lemma 2.2), leaf and residual boundaries (Lemma 2.3), full domains (`IsFullDomain`, Definition 2.4), and the outer/edge boundary identity (Proposition 2.5, Remark 2.6).
- **`Papers/arxiv_2604_18769/IsoperimetricProfile.lean`** (Section 3): Exact inner vertex-isoperimetric profile `I_d(k)` (Theorem 3.1, Lemma 3.2, Lemma 3.3, Lemma 3.4), optimal domain constructions (Cases (i)–(iii) and Figure 1), and inner/outer/edge Cheeger constants.
- **`Papers/arxiv_2604_18769/OptimalDomains.lean`** (Section 4): Optimal domains (`IsOptimalDomain`), metric-ball cardinality formulas and optimality, boundary branching excess `τ(D)` (Definition 4.1, Eqs. (4.1)–(4.2)), branching excess formula and bounds (Lemma 4.2), optimality criterion `τ(D) ≤ d - 2` (Theorem 4.3), and corollaries (Corollary 4.4).
- **`Papers/arxiv_2604_18769/FullDomains.lean`** (Section 5): Equivalent characterizations of full domains (Theorem 5.1 with adjusted formulation `(f')` and counterexample `counterexample_thm5_1_f_implies_a`), Remark 5.2 on `|D| = 2` and `d = 2`, and Corollary 5.3 (repaired for `|D| ≥ 2` or `d ≥ 3`, with counterexample `counterexample_cor5_3_d2_singleton`).
- **`Papers/arxiv_2604_18769/GluingAndExamples.lean`** (Section 4 Figures 2–3, Section 6, Section 7.1 Lemma 7.1): Concrete Section 4 domains in `T_5` (Figures 2–3), vertex gluing (Definition 6.1, `IsGluing`, counterexample `counterexample_literal_gluing` to literal boundary-only intersection, leaf attachment Example 6.2), Proposition 6.3, Corollary 6.4, full-subdomain gluing specialization, and indecomposability of full domains (Lemma 7.1).
- **`Papers/arxiv_2604_18769/StemDiagram.lean`** (Section 7.3): Abstract stem diagrams (Definition 7.6), basic inequalities (Eq. (7.3)), edge-count identity `m + l = τ* + 1` (Lemma 7.7), Euler characteristic and stem bounds (Corollary 7.8), max-degree bound `deg ≤ τ* + 1`, leaf-coloring and red-edge subdivision constructions, and all 12 isomorphism classes of stem diagrams with `τ* ≤ 3`.
- **`Papers/arxiv_2604_18769/StemDecomposition.lean`** (Sections 7.1–7.2, Remark 7.9): Canonical decomposition of domains into full components `F_i = B_i ∪ (R(D) ∩ ∂' B_i)` and pure residual vertices `R_0` (Lemma 7.3, Theorem 7.2), quotient-graph stem construction `D*` via `SimpleGraph.quotientGraph` (Definition 7.4, Proposition 7.5), bridge to `IsStemDiagram` (`tauStar_stemGraph_eq_tau`), and bounds on `τ(D)` and the number of full components (Remark 7.9).
- **`Papers/arxiv_2604_18769/ReconstructionGraph.lean`** (Section 7.4, Definition 7.10, Lemma 7.12): Admissible reconstruction data (`ReconstructionDatum`, with sharp two-vertex admissibility condition `|F_i| = 2 → deg_{G*}(b_i) ≤ 1`), disjoint union `X`, quotient graph `G = X / ~`, projection `π : G → G*` (Eq. (7.4)), vertex partition, branch components, degree identities, and tree proof (Lemma 7.12).
- **`Papers/arxiv_2604_18769/Reconstruction.lean`** (Section 7.4, Theorem 7.13, Section 7.2 stem examples): Forward and converse directions of the Reconstruction Theorem (`reconstruction_forward`, `canonicalReconstructionDatum`, `reconstruction_converse`), commutative diagram `ρ ∘ φ = φ* ∘ π`, counterexample `counterexample_literal_ARD` to literal Definition 7.10, concrete Remark 7.11 reconstruction, and Section 7.2 stem invariants.
