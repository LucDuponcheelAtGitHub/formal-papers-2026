# Containments of Tensor Network Varieties (`arXiv:2601.19805v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sofía Garzón Mora and Christian Haase, *Containments of Tensor Network Varieties*, using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All notes below concern statements in the compiled LaTeX source (`main.tex`, `arXiv:2601.19805v1`) under the paper's standing assumptions.

### 1. Uncoupled Cover Hypotheses in Lemma 2.14 (`main.tex` lines 658–670)

* **Compiled source statement**: Lemma 2.14 assumes (1) that $\operatorname{TNS}(\overline{\mathcal{T}})$ is trivially contained in $\operatorname{TNS}(\overline{\mathcal{T}'})$ (each vertex $v'$ of $\mathcal{T}'$ admits a DOAD cover of $\downarrow v'$ or $\uparrow v'$ with $\prod_i f(v_i) \le f'(v')$), and separately (2) that every $\downarrow v'$ or $\uparrow v'$ is a union of at most $c$ DOAD sets of $\mathcal{T}$, and concludes $\operatorname{TNS}(r\,\overline{\mathcal{T}}) \subseteq \operatorname{TNS}(r^c\,\overline{\mathcal{T}'})$ for all $r \in \mathbb{N}$.
* **Note**: When the cover of size $\le c$ in (2) is not required to simultaneously witness the dimension-product inequality $\prod_i f(v_i) \le f'(v')$ in (1), the conclusion does not hold.
* **Compiling counterexample**: In [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean) (`containmentCounterexampleSource`, `containmentCounterexample_hypotheses`, `not_tns_scaleNetwork_subset_containment_counterexample`), take $\mathcal{T} = \mathcal{T}' = H\mathcal{T}_2$ on $4$ leaves, $c = 1$, $r = 2$, target network $N' = \mathbb{1}$, and source network $N$ with $f(v) = 1$ on leaves and $f(v) = 2$ on internal nodes. Every vertex of $\mathcal{T}'$ is covered by $1$ DOAD set (itself), and `TriviallyContained` holds via leaf-singleton covers ($\prod 1 = 1 \le 1$), yet at $r = 2$ a $2$-pair matching tensor lies in $\operatorname{TNS}(2 N)$ while having flattening rank $4 > 2^1 \cdot 1$ at $\{0, 1\}$.
* **Amended statement formalized**: `TriviallyContainedBounded` and `tns_scaleNetwork_subset_of_triviallyContainedBounded` in [`ContainmentExponents.lean`](Papers/arxiv_2601_19805/ContainmentExponents.lean) require a single DOAD cover at each $v'$ to satisfy both $k \le c$ and $\prod_{i=1}^k f(v_i) \le f'(v')$.

### 2. Third and Fourth Poset Terms in Theorem 3.3 (`main.tex` lines 739–757)

* **Compiled source statement**: The printed display in Theorem 3.3 writes the third and fourth inner terms as $m(\mathcal{T}_{\le \bigvee(\mathcal{L} \setminus S)} \cap \mathcal{T}_{\ge S}) + 1$ and $m(\mathcal{T}_{\le \bigvee S} \cap \mathcal{T}_{\ge \mathcal{L} \setminus S}) + 1$.
* **Note**: Any nonempty subposet $\mathcal{T}_{\le \bigvee(\mathcal{L} \setminus S)} \cap \mathcal{T}_{\ge S}$ has $\bigvee(\mathcal{L} \setminus S)$ as its unique greatest element, because $\ell \le \bigvee(\mathcal{L} \setminus S)$ only needs to be joined above any element of $S$ that happens to lie below $\bigvee(\mathcal{L} \setminus S)$, so if $v \in \mathcal{T}_{\le \bigvee(\mathcal{L} \setminus S)} \cap \mathcal{T}_{\ge S}$ then $\bigvee(\mathcal{L} \setminus S)$ is itself above $v$ and hence in $\mathcal{T}_{\ge S}$. Thus `literalPosetTerm3 T S ≤ 2` universally (`literalPosetTerm3_le_two` in [`PosetCovers.lean`](Papers/arxiv_2601_19805/PosetCovers.lean)), which forces the literal printed minimum-maximum expression (`literalPosetExponent` in [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean)) to be $\le 2$ for every pair of full binary trees.
* **Compiling counterexample**: In [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean), `literalPosetExponent_le_two` proves `literalPosetExponent T T' ≤ 2` unconditionally, while `not_isTensorNetworkExponent_literalPosetExponent_exampleEightLeaf` shows that for the eight-leaf tree `exampleEightLeafTree` (Figure 7) and `trainTrackTree 8`, `literalPosetExponent` is not a tensor network exponent because every exponent for that pair is at least $3$ (`three_le_of_isTensorNetworkExponent_exampleEightLeaf_trainTrack`).
* **Amended statement formalized**: Following the covering argument at `main.tex` lines 778–781 (`"cover the rest of S"`, even though line 779 literally repeats `\tree_{\le w} \cap \tree_{\ge S}`), `posetCoverBound` and `posetExponent` in [`PosetCovers.lean`](Papers/arxiv_2601_19805/PosetCovers.lean) replace $\cap \mathcal{T}_{\ge S}$ and $\cap \mathcal{T}_{\ge \mathcal{L} \setminus S}$ with set differences $\setminus \mathcal{T}_{\ge \mathcal{L} \setminus S}$ and $\setminus \mathcal{T}_{\ge S}$, respectively, and `isTensorNetworkExponent_posetExponent` in [`ContainmentExponents.lean`](Papers/arxiv_2601_19805/ContainmentExponents.lean) proves the resulting bound is a genuine tensor network exponent.

### 3. Non-Empty DOAD Sets of `T𝒯_n` in Remark 4.2 (`main.tex` lines 851–856)

* **Compiled source statement**: Remark 4.2 states that the non-empty DOAD sets of $T\mathcal{T}_n$ are precisely the initial and terminal intervals $\{1, \dots, \ell\}$ and $\{\ell, \dots, n\}$.
* **Note**: For $n \ge 3$ and any interior leaf $\ell \in \{2, \dots, n - 1\}$, the leaf singleton $\{\ell\} = \downarrow \ell$ and its complement $\{\ell\}^c = \uparrow \ell$ also belong to $\operatorname{DOAD}(T\mathcal{T}_n)$ and are neither initial nor terminal intervals.
* **Compiling witness**: `singleton_interior_mem_doadSets_trainTrackTree_three` in [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean) exhibits `{(1 : Fin 3)} ∈ (trainTrackTree 3 _).doadSets` while proving it is not equal to any `Set.Iic ℓ` or `Set.Ici ℓ`; `mem_doadSets_trainTrackTree_iff` in [`PlaneTrees.lean`](Papers/arxiv_2601_19805/PlaneTrees.lean) characterizes the exact collection $\operatorname{DOAD}(T\mathcal{T}_n)$.

### 4. Leaf-Label Typo at Height Example (Figure 4, `main.tex` line 870)

* **Compiled source statement**: Referring to Figure 4 (where the leaves are `00`, `010`, `011`, `10`, `110`, `111`), `main.tex` line 870 writes *"the leaf labeled 01 in Figure 4 has height 0"*, followed by *"The sequence of heights for the leaves of tree in Figure 4 is 0,1,0,1,2,0"*.
* **Clarification**: In Figure 4, `01` is an internal node and the six leaves `00, 010, 011, 10, 110, 111` have heights `[0, 1, 0, 1, 2, 0]` (`heights_exampleSixLeafPlaneTree` in [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean)); `codeHeight` at both `01` and `011` is `0`.

### 5. Permuted Four-Leaf Containment Matrix (`main.tex` lines 1218–1226)

* **Compiled source statement**: Section 5.1 states that for $n = 4$, *"we obtain the following $2 \times 2 \times 24$ tensor of tensor network exponents which can be described by the matrix $\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$ once per each of the 24 permutations."*
* **Note**: While the $2 \times 2$ matrix of exponents for $\{H\mathcal{T}_2, T\mathcal{T}_4\}$ is indeed all $1$s under the identity permutation (and permutations preserving the partition $\{\{0, 1\}, \{2, 3\}\}$, proved in `posetExponent_and_exponent_one_four_leaf_id`), permutations such as the transposition $\pi = (1\ 2)$ map $\{0, 1\}$ to $\{0, 2\}$, which is not a DOAD set of either tree.
* **Compiling counterexample**: In [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean), `posetExponent_four_leaf_swap_eq_two` proves `posetExponent T (T'.mapLeaves (Equiv.swap 1 2)) = 2` for all four pairs $T, T' \in \{H\mathcal{T}_2, T\mathcal{T}_4\}$, `not_tns_four_leaf_swap_subset` exhibits a $2$-pair matching tensor demonstrating non-inclusion at $(r^2 - 1)$ for all $r \ge 2$, and `not_isTensorNetworkExponent_four_leaf_swap_one` proves that `1` is not a tensor network exponent for any of those four swapped pairs (whereas `2` is).

### 6. Leaf Index and Non-Sharpness Claim in Remark 5.1 and Figure 7 (`main.tex` lines 1238–1291)

* **Compiled source statement**: Remark 5.1 states of Figure 7 ($T$ compared to $T\mathcal{T}_8$): *"Here, using Theorem 3.3, the leaf $l = 01101$ will give us the bound $\mathcal{E}_{\mathcal{T},\mathcal{T}'} = 3$. However, a generic tensor $t$ in $\operatorname{TNS}(\overline{\mathcal{T}})$ satisfies $\dim((\bigotimes_{\ell \in \uparrow v} V_\ell)^* \llcorner t) \le f_v$, where $f_v = 2$ for all $v \in \mathcal{V}$."*
* **Note**:
  1. In `exampleEightLeafPlaneTree` (Figure 7), leaf `01101` is index `3` (`Fin 8`), whose initial interval `{0, 1, 2, 3}` has complement `{4} ∪ {5, 6, 7} = ↓(0111) ∪ ↓1`, giving `posetCoverBound exampleEightLeafTree (Set.Iic 3) = 2` (`posetCoverBound_exampleEightLeaf_leaf3`). The bound `3` occurs instead at the neighboring leaf `01100` (index `2`), where `posetCoverBound exampleEightLeafTree (Set.Iic 2) = 3` and `posetExponent exampleEightLeafTree (trainTrackTree 8 _) = 3` (`posetCoverBound_exampleEightLeaf_leaf2`, `posetExponent_exampleEightLeaf_trainTrack`).
  2. Moreover, the DOAD bound `3` is actually tight for `exampleEightLeafTree` into `trainTrackTree 8`: `not_tns_exampleEightLeaf_subset_trainTrack` and `three_le_of_isTensorNetworkExponent_exampleEightLeaf_trainTrack` in [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean) prove via a $3$-pair matching tensor that every tensor network exponent for `(exampleEightLeafTree, trainTrackTree 8)` is at least $3$, so $\operatorname{TNS}(r\,\overline{\mathcal{T}}) \not\subseteq \operatorname{TNS}(r^c\,T\overline{\mathcal{T}}_8)$ whenever $c < 3$. (Setting $f_v = 2$ at every vertex in $\overline{\mathcal{T}}$ bounds flattening ranks on $\overline{\mathcal{T}}$ by $2$, whereas scaling $r \mapsto 2r$ still produces tensors in $\operatorname{TNS}(r\,\overline{\mathcal{T}})$ of flattening rank $r^3$ at $\{0, 1, 2\}$.)

## Source & Attribution

- **Title**: *Containments of Tensor Network Varieties*
- **Author(s)**: Sofía Garzón Mora, Christian Haase
- **Copyright**: Copyright © 2026 Sofía Garzón Mora, Christian Haase (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.19805 (`arXiv:2601.19805v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, structural figures, and integer-programming formulations in `main.tex` (compiled lines 1–1455 up to `\end{document}`), entirely under standard Lean axioms without `sorry` or external axiom pillars:

* **Full binary & plane trees (§2.1, §4.1)**: `FullBinaryTree`, internal nodes `nodes` (`|𝒩| = |L| - 1`), vertex poset order `≤`, joins `lca`, upper/lower sets, `numMaxima`, descendant and anti-descendant leaf sets `DOAD(𝒯)`, plane binary trees `BinaryTreeShape`, `0/1` addresses, and vertex/dual heights `h_v`, `h^*_v`.
* **Tensor networks & contractions (§2.2, §2.4)**: `TensorNetwork`, `unitNetwork`, `scaleNetwork`, `tns` inside `PiTensorProduct 𝕜 V`, tensor contractions `V₁* ⌞ t`, transpose rank equality, disjoint-union flattening rank submultiplicativity, Proposition 2.8 (`mem_tns_iff_flatteningRank_le`), root-dimension irrelevance, and the two-leaf matrix rank identity.
* **Inverse inclusions & Hackbusch Conjecture (§2.3)**: Propositions 2.3–2.4 (`tns_trainTrack_subset_hierarchical`, `tns_hierarchical_subset_trainTrack`), the exact matching-tensor flattening formula `flatteningRank_matchingTensor`, Proposition 2.6 (`not_tns_trainTrack_subset_hierarchical_pred`, Buczyńska–Buczyński–Michałek Prop. 4.6), and Theorem 2.5 (`hackbusch_conjecture_not_subset`, Hackbusch Conjecture / BBM15 Thm. 4.3).
* **Containment lemmas & exponents (§2.4, §3, §4, §5.2)**: Lemma 2.10 (`pairwise_disjoint_of_minimal_doad_cover`), Lemma 2.11 (`asymptotic_tns_containment_rpow`, `asymptotic_tns_containment`), Lemmas 2.13–2.14 (`tns_subset_of_triviallyContained`, `tns_scaleNetwork_subset_of_triviallyContainedBounded`), Definition 3.1 (`IsTensorNetworkExponent`), Proposition 3.2 (`isTensorNetworkExponent_half_card`), Theorem 3.3 (`posetExponent`, `isTensorNetworkExponent_posetExponent`, and exactness `posetCoverBound_le_of_isDoadCoverable`), Remark 4.1 (`IsTensorNetworkExponent.mul`), Corollary 4.5, Theorem 4.6, Corollary 4.7, and the Section 5.2 `{0, 1}` integer program (`IPSolution`).
* **Examples, figures & discrepancy repairs (§4–§6)**: Figures 4, 6, 7 (`exampleSixLeafPlaneTree`, `nonSharpPlaneTreeA`/`B`, `exampleEightLeafPlaneTree`), Remark 4.8 tight exponent `1`, the four-leaf identity/swap comparison (`§5.1`), Remark 5.1, finite-dimensional ambient saturation (`§6`), `Polynomial ℝ` non-vacuity witnesses, and compiling counterexamples for the statement discrepancies documented in `## Formalization Notes`.
* **External data boundary**: The external Sage/Python computational tables for $n = 5, 6, 7, 8$ hosted in the companion GitHub repository cited at `main.tex` line 1228 and the two informal open research questions in Section 6.1 (`main.tex` lines 1426–1439) are outside the theorem scope.

## Modules

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_2601_19805`](Papers/arxiv_2601_19805/) | Root umbrella re-exporting all formalization modules |
| [`Trees.lean`](Papers/arxiv_2601_19805/Trees.lean) | Full binary trees, vertex poset, LCA, `numMaxima`, DOAD sets |
| [`BinaryAddresses.lean`](Papers/arxiv_2601_19805/BinaryAddresses.lean) | Plane binary trees, `0/1` addresses, heights, `H𝒯_k`, `T𝒯_n` |
| [`Defs.lean`](Papers/arxiv_2601_19805/Defs.lean) | Tensor networks `𝒯̄`, `unitNetwork`, `scaleNetwork`, `tns` |
| [`Contraction.lean`](Papers/arxiv_2601_19805/Contraction.lean) | Tensor contractions, flattening ranks, Proposition 2.8 |
| [`PlaneTrees.lean`](Papers/arxiv_2601_19805/PlaneTrees.lean) | Ordered plane tree intervals, `DOAD(T𝒯_n)`, height & `H𝒯_k` covers |
| [`PosetCovers.lean`](Papers/arxiv_2601_19805/PosetCovers.lean) | Lemma 2.10, DOAD covers, poset bounds, integer program `IPSolution` |
| [`ContainmentExponents.lean`](Papers/arxiv_2601_19805/ContainmentExponents.lean) | Lemmas 2.11, 2.13–2.14, Props 2.3–2.4, exponents (Thms 3.3, 4.6, Cors 4.5, 4.7) |
| [`HackbuschConjecture.lean`](Papers/arxiv_2601_19805/HackbuschConjecture.lean) | Matching tensors, Proposition 2.6, Theorem 2.5 (Hackbusch Conjecture) |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2601_19805/ExamplesAndErrata.lean) | Figures 4, 6, 7, 4-/8-leaf exponents, `## Formalization Notes` counterexamples, non-vacuity |
