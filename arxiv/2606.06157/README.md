# Spectral Radius and Maximum Matching Covered Graphs with Bounded Matching Number (`arXiv:2606.06157v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Xinying Tang and Wenqian Zhang, *Spectral radius and maximum matching covered graphs with bounded matching number* (`arXiv:2606.06157v1`, `paper.tex`).

All definitions, lemmas, propositions, and theorems across Sections 1–4 of the paper—including the cited spectral tools, the extremal characterization in $\mathcal{G}_{n,k}$, the Gallai–Edmonds reduction, the main theorem (`theorem_main`), and its specialization to graphs without perfect matchings (`theorem_1`)—are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Three minor discrepancies in Sections 2–3—the omitted nonemptiness hypothesis $W \neq \emptyset$ in Lemma `\label{eigenvector trans}` (`paper.tex:170-172`, `arXiv:2606.06157v1`) and two intermediate proof-step discrepancies in Section 3—are resolved with concrete counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Spectral radius and maximum matching covered graphs with bounded matching number*
- **Author(s)**: Xinying Tang, Wenqian Zhang
- **Copyright**: Copyright © 2026 Xinying Tang, Wenqian Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06157 (`arXiv:2606.06157v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers.arxiv_2606_06157` (`Papers/arxiv_2606_06157.lean`): top-level umbrella module re-exporting the five paper submodules.
- `Papers.arxiv_2606_06157.Defs` (`Defs.lean`): defines the extremal graphs `G0Graph`, `HbGraph`, and `H0Graph` on canonical clique-join carriers, the graph family `InFamilyG`, matching numbers and membership in `InFamilyG`, equitable quotient matrices `quotientMatHb` and `quotientMatG0`, characteristic polynomials `phiHb`, `phiG0`, and `phiH0`, and spectral-radius root characterizations.
- `Papers.arxiv_2606_06157.SpectralComparison` (`SpectralComparison.lean`): proves `adjSpectralRadius_G0Graph_gt`, the Case 1 remainder decomposition (`eval_phiHb_eq_mul_phiG0_add_case1Remainder`), the strict-positivity endpoint counterexample (`exists_case1RemainderFactor_eq_zero`), the sharp Case 1 spectral bound (`adjSpectralRadius_HbGraph_lt_G0Graph`), the Case 2 difference factorization (`eval_phiHb_sub_eval_phiH0`), and the Case 2 spectral bound (`adjSpectralRadius_HbGraph_lt_H0Graph`).
- `Papers.arxiv_2606_06157.ComponentReduction` (`ComponentReduction.lean`): proves the saturation-step counterexample (`erratumClaim1_counterexample`) and the sharp component-reduction bound (`claim1_reduction`) via component saturation, merging, and eigenvector edge transfer.
- `Papers.arxiv_2606_06157.MainLemma` (`MainLemma.lean`): formalizes `lemma_subgraph`, `lemma_eigenvector_trans` (with counterexample `erratumEigenvectorTrans_counterexample` and sharp `W.Nonempty` repair), `theorem_interlacing`, `claim1_extremal`, `main_lemma_case1`, `main_lemma_case2`, and `main_lemma`.
- `Papers.arxiv_2606_06157.MainTheorem` (`MainTheorem.lean`): formalizes `lemma_gallai_edmonds`, `lemma_C_eq_empty`, non-coveredness of `G0Graph` and `H0Graph`, `inFamilyG_of_not_isMaximumMatchingCovered`, `theorem_main_case1`, `theorem_main_case2`, `theorem_main`, `theorem_1`, `isMaximumMatchingCovered_HbGraph_one`, and the joint non-vacuity witnesses (`theorem_main_case1_pos_witness`, `theorem_main_case1_exc_witness`, `theorem_main_case2_pos_witness`, `theorem_main_case2_exc_witness`, `theorem_1_even_pos_witness`, `theorem_1_even_exc_witness`, `theorem_1_odd_pos_witness`, `theorem_1_odd_exc_witness`).

### Reusable Library Extensions

General graph-theoretic and spectral infrastructure used by this formalization is implemented on canonical `SimpleGraph` and `Matrix` types in:

- `PaperLib.Combinatorics.SimpleGraph.MaximumMatchingCovered`: `SimpleGraph.IsMaximumMatchingCovered`, Gallai–Edmonds partition `D(G), A(G), C(G)` and component properties, positive surplus, maximum-matching structure, and the Niu–Lian–Wang criterion `SimpleGraph.Connected.isMaximumMatchingCovered_iff_gallaiEdmondsC_empty_and_isIndepSet_A`.
- `PaperLib.Combinatorics.SpectralGraph.EigenvectorTransfer`: `SimpleGraph.transferEdges`, subgraph spectral-radius monotonicity/equality (`SimpleGraph.Subgraph.adjSpectralRadius_coe_le`, `SimpleGraph.Connected.adjSpectralRadius_coe_eq_iff`), and strict spectral-radius increase under eigenvector edge transfer (`SimpleGraph.Connected.adjSpectralRadius_lt_transferEdges`).

## Source-to-Lean Correspondence

| Source Reference (`paper.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Section 1, Theorem `\label{1}` (`paper.tex:137-145`) | `Papers.arxiv_2606_06157.theorem_1` |
| Section 1, Theorem `\label{main}` (`paper.tex:149-153`) | `Papers.arxiv_2606_06157.theorem_main`, `theorem_main_case1`, `theorem_main_case2` |
| Section 2, Lemma `\label{subgraph}` (`paper.tex:164-166`) | `Papers.arxiv_2606_06157.lemma_subgraph` |
| Section 2, Lemma `\label{eigenvector trans}` (`paper.tex:170-172`) | `Papers.arxiv_2606_06157.lemma_eigenvector_trans`, `erratumEigenvectorTrans_counterexample` |
| Section 2, Theorem `\label{interlacing}` (`paper.tex:178-180`) | `Papers.arxiv_2606_06157.theorem_interlacing` |
| Section 3, Family $\mathcal{G}_{n,k}$ (`paper.tex:188`) | `Papers.arxiv_2606_06157.InFamilyG` |
| Section 3, Lemma `\label{main lemma}` (`paper.tex:194-198`) | `Papers.arxiv_2606_06157.main_lemma`, `main_lemma_case1`, `main_lemma_case2` |
| Section 3, Claim 1 (`paper.tex:204-217`) | `Papers.arxiv_2606_06157.claim1_reduction`, `claim1_extremal`, `erratumClaim1_counterexample` |
| Section 3, Cases 1–2 (`paper.tex:249-431`) | `Papers.arxiv_2606_06157.adjSpectralRadius_HbGraph_lt_G0Graph`, `adjSpectralRadius_HbGraph_lt_H0Graph`, `exists_case1RemainderFactor_eq_zero` |
| Section 4, Gallai–Edmonds Structure Theorem (`paper.tex:446-453`) | `Papers.arxiv_2606_06157.lemma_gallai_edmonds` |
| Section 4, Lemma `\label{C(G)=0}` (`paper.tex:457-459`) | `Papers.arxiv_2606_06157.lemma_C_eq_empty` |
| Section 4, proof of Theorem `\label{main}` (`paper.tex:465-490`) | `not_isMaximumMatchingCovered_G0Graph`, `not_isMaximumMatchingCovered_H0Graph`, `inFamilyG_of_not_isMaximumMatchingCovered` |

## Formalization Notes

The compiled main theorems and structural characterizations of Tang–Zhang (*Spectral radius and maximum matching covered graphs with bounded matching number*, `arXiv:2606.06157v1`, `paper.tex`) are formalized under standard Lean axioms. Three minor discrepancies appear in Sections 2 and 3—one omitted nonemptiness hypothesis in Lemma `\label{eigenvector trans}` and two intermediate proof-step discrepancies inside the proof of Lemma `\label{main lemma}`—and are recorded below with concrete counterexamples and verified repairs.

### 1. Matching-Number Preservation in Claim 1 (`paper.tex:208, 210, 216`, `arXiv:2606.06157v1`)

### Discrepancy

In the proof of Claim 1 (`paper.tex:208`), given $G \in \mathcal{G}_{n,k}$ with $S \subseteq V(G)$, $|S| \ge 2$, and $c(G - S) \ge |S| + k$, the paper forms $G_1$ by adding all missing edges incident to $S$ and within each connected component $Q_i$ of $G - S$, and asserts: *"Clearly, $G_1 \in \mathcal{G}_{n,k}$."* The same membership assertion is made after merging components into $G_2$ (`paper.tex:210`) and after moving a vertex between nontrivial components into $G_3$ (`paper.tex:216`).

Saturating $S$ and an even-order component $Q_i$ of $G - S$ can increase the matching number beyond $\frac{n - k}{2}$, so $G_1$ need not lie in $\mathcal{G}_{n,k}$. For $n = 8$ and $k = 2$, let $V = \{0, \dots, 7\}$, $S = \{0, 1\}$, and let $G$ (`erratumClaim1G`) have universal vertex $0$, edges $\{2, 3\}$ and $\{4, 5\}$, and vertices $1, 6, 7$ adjacent only to $0$. Then:

- $G - S$ has $4 = |S| + k$ components $\{2, 3\}, \{4, 5\}, \{6\}, \{7\}$;
- any matching can match at most one vertex of $\{1, 6, 7\}$ (only to $0$), leaving at least two of $\{1, 6, 7\}$ unmatched, so $\nu(G) \le 3 = \frac{8 - 2}{2}$ and $G \in \mathcal{G}_{8, 2}$;
- saturating $S$ and the components of $G - S$ produces $G_1$ (`erratumClaim1G1`), which admits the size-$4$ matching $\{\{0, 6\}, \{1, 7\}, \{2, 3\}, \{4, 5\}\}$, so $\nu(G_1) \ge 4 > 3$ and $G_1 \notin \mathcal{G}_{8, 2}$.

### Counterexample and Repair

- **Counterexample (`ComponentReduction.lean`)**: `Papers.arxiv_2606_06157.erratumClaim1_counterexample` proves under standard Lean axioms that `erratumClaim1G ≤ erratumClaim1G1`, `InFamilyG erratumClaim1G 8 2`, `Nat.card (erratumClaim1G1.induce ({0, 1} : Set (Fin 8))ᶜ).ConnectedComponent = 4`, and `¬ InFamilyG erratumClaim1G1 8 2`.
- **Repair (`ComponentReduction.lean`, `Defs.lean`)**: `Papers.arxiv_2606_06157.claim1_reduction` carries out the saturation, component merging, and eigenvector edge-transfer steps inside the structural superclass requiring $|V| = n$, $|S| \ge 2$, and $c(G - S) \ge |S| + k$ (without demanding that intermediate graphs preserve $\nu \le \frac{n - k}{2}$), yielding $\rho(G) \le \rho(H_{|S|})$ with equality if and only if $G \simeq H_{|S|}$. Membership of the final extremal graphs $H_b$ in $\mathcal{G}_{n,k}$ is established directly in `Papers.arxiv_2606_06157.HbGraph_mem_inFamilyG` (`Defs.lean`).

### 2. Strict Endpoint Inequality for $h(n - k - 2)$ in Case 1 (`paper.tex:332`, `arXiv:2606.06157v1`)

### Discrepancy

In Case 1 ($k \ge 1$, $2 \le b < \frac{n - k}{2}$, $n \le 3k + 6$), the polynomial remainder factor is defined as $h(x) = (4k + 4b - 4)x + 8b(b + k - 1) - n^2 + k^2$ (`paper.tex:321`). After verifying $h(2b + k + 2 - k - 2) \ge 16 > 0$ and $h(3k + 6 - k - 2) \ge 0$, the proof concludes (`paper.tex:332`): *"Hence $h(x) > h(n - k - 2) > 0$ for $x > n - k - 2$."*

At the boundary $k = 1$, $b = 2$, $n = 3k + 6 = 9$ (all standing and Case 1 conditions hold: $2 \mid 9 - 1$, $2 < \frac{9 - 1}{2} = 4$, and $2b + k + 2 = 7 \le 9 \le 9$), one has

$$h(9 - 1 - 2) = 8 \cdot 6 + 16 \cdot 2 - 81 + 1 = 48 + 32 - 81 + 1 = 0,$$

so strict positivity fails at the endpoint $x = n - k - 2$.

### Counterexample and Repair

- **Counterexample (`SpectralComparison.lean`)**: `Papers.arxiv_2606_06157.case1RemainderFactor_at_k1_b2_n9_eq_zero` and `Papers.arxiv_2606_06157.exists_case1RemainderFactor_eq_zero` prove under standard Lean axioms that all standing and Case 1 hypotheses are satisfied at $(n, k, b) = (9, 1, 2)$ while `case1RemainderFactor 9 1 2 ((9 : ℝ) - 1 - 2) = 0`.
- **Repair (`SpectralComparison.lean`)**: `Papers.arxiv_2606_06157.case1RemainderFactor_at_endpoint_nonneg` proves $h(n - k - 2) \ge 0$, and `Papers.arxiv_2606_06157.case1RemainderFactor_pos_of_gt` uses the strictly positive slope $4k + 4b - 4 > 0$ to obtain $h(x) > 0$ for all $x > n - k - 2$. Since `adjSpectralRadius_G0Graph_gt` establishes $\rho(G_0) > n - k - 2$ strictly, $h(x) > 0$ still holds for all $x \ge \rho(G_0)$, preserving the proof of `adjSpectralRadius_HbGraph_lt_G0Graph`.

### 3. Omitted Nonemptiness Hypothesis $W \neq \emptyset$ in Lemma `\label{eigenvector trans}` (`paper.tex:170-172`, `arXiv:2606.06157v1`)

### Discrepancy

Lemma `\label{eigenvector trans}` (`paper.tex:170-172`, `arXiv:2606.06157v1`, stated as a variation of Cvetković–Rowlinson–Simić Theorem 8.1.3) omits the assumption $W \neq \emptyset$: for a connected graph $G$ with Perron vector $\mathbf{x}$, disjoint vertex subsets $U, W \subseteq V(G)$, $v \in V(G) - W$ with no edges between $v$ and $W$, and $\sum_{u \in U} x_u \le \sum_{w \in W} x_w$, it concludes $\rho(G') > \rho(G)$ where $G'$ deletes edges between $v$ and $U - v$ and adds edges between $v$ and $W$.

When $W = \emptyset$ and $U = \emptyset$, no edges are deleted or added ($G' = G$), so the strict inequality $\rho(G') > \rho(G)$ fails. Specifically, for $G = K_2$ on $\{0, 1\}$, $v = 0$, $U = \emptyset$, $W = \emptyset$, and positive Perron eigenvector $\mathbf{x} = (1, 1)'$, $G$ is connected, $U$ and $W$ are disjoint, $v \notin W$, there are no edges between $v$ and $W$, and $\sum_{u \in U} x_u = 0 \le 0 = \sum_{w \in W} x_w$, yet $G' = G$ and $\rho(G') = \rho(G) = 1$.

### Counterexample and Repair

- **Counterexample (`MainLemma.lean`)**: `Papers.arxiv_2606_06157.erratumEigenvectorTrans_counterexample` proves under standard Lean axioms that all literal hypotheses of Lemma `\label{eigenvector trans}` (including `G.Connected`, `∀ i, 0 < x i`, `x ≠ 0`, `G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x`, `Disjoint U W`, `v ∉ W`, `∀ w ∈ W, ¬ G.Adj v w`, and `∑ u ∈ U, x u ≤ ∑ w ∈ W, x w`) hold for `G = (⊤ : SimpleGraph (Fin 2))`, `v = 0`, `U = ∅`, `W = ∅`, and `x = Function.const (Fin 2) 1`, while `G' = G` and `¬ (G.adjSpectralRadius < G'.adjSpectralRadius)`.
- **Repair (`MainLemma.lean`, `ComponentReduction.lean`)**: `Papers.arxiv_2606_06157.lemma_eigenvector_trans` adds the sharp hypothesis `(hW : W.Nonempty)` (backed by `SimpleGraph.Connected.adjSpectralRadius_lt_transferEdges` in `PaperLib/Combinatorics/SpectralGraph/EigenvectorTransfer.lean`). Downstream edge transfers in `ComponentReduction.lean` apply transfer only onto a nonempty component clique $Q_{i_0}$ (`hW_ne`), so the proofs of Claim 1, Lemma `\label{main lemma}`, and Theorem `\label{main}` are unaffected.
