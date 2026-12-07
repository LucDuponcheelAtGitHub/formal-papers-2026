# On the $m$-Graph of a Finite Abelian Group (`arXiv:2601.10830`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Ayman Badawi, *On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`, `v2`, submitted `2026-01-15`, updated `2026-01-19`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *On the $m$-graph of a finite Abelian Group*
- **Author(s)**: Ayman Badawi
- **Copyright**: Copyright © 2026 Ayman Badawi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.10830 (`arXiv:2601.10830v1`, `v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Structure

The formalization covers the definitions, theorems, propositions, lemmas, corollaries, remarks, and mathematical examples in Sections 1–4 of `Badawi_m_graph_finite_abelian_group.tex` (with statement refinements, sharp repairs, and compiling counterexamples documented in [`## Formalization Notes`](#formalization-notes)). Note that the figure image files `pic1.jpg`, `pic2.jpg`, and `pic3.jpg` referenced in `Badawi_m_graph_finite_abelian_group.tex` are not included in the local source archive, while all mathematical claims for Examples 2.1, 2.5, and 3.2 stated in the text are formalized directly.

All declarations across `Papers/arxiv_2601_10830/*.lean` live inside `namespace Papers.arxiv_2601_10830`, and all modules build cleanly via [`Papers/arxiv_2601_10830.lean`](Papers/arxiv_2601_10830/):

| Module | Paper Coverage | Main Declarations |
| :--- | :--- | :--- |
| [`Basic.lean`](Papers/arxiv_2601_10830/Basic.lean) | Sections 1–2 (`m-G`, Remark 1.1, Example 2.1, Theorem 2.2, Corollary 2.4, Example 2.5, Lemma 2.6, Section 4 Definition 4.2 `(d_1, \dots, d_r)-PG`) | `SimpleGraph.orbitGraph`, `SimpleGraph.orbitHit`, `Group.mGraph`, `AddGroup.mGraph`, `AddCommGroup.prodMGraph`, `SimpleGraph.IsTree.chromaticNumber_eq_two`, `SimpleGraph.IsTree.diam_eq_sSup_path_length`, `AddGroup.connected_mGraph_iff`, `AddGroup.connected_mGraph_iff_exists_mul_of_squarefree`, `ZMod.exists_mul_eq_iff`, `ZMod.natCard_mul_eq` |
| [`CyclicDegreeTree.lean`](Papers/arxiv_2601_10830/CyclicDegreeTree.lean) | Section 3 degrees & tree structure (Theorem 3.1, Example 3.2, Lemma 3.3, Theorem 3.4, Corollary 3.5(2)–(6), Theorem 3.6, Remark 3.18, Example 3.19 $n = 72$ count) | `ZMod.degree_mGraph_zero`, `ZMod.degree_mGraph_of_not_dvd`, `ZMod.degree_mGraph_of_dvd`, `ZMod.pow_nsmul_eq_zero_iff_gcd_pow_nsmul_eq_zero`, `AddGroup.isTree_mGraph_of_connected`, `ZMod.card_degree_eq_succ_gcd`, `ZMod.exists_equiv_nsmul_gcd_comm`, `AddGroup.mGraph_iso_gcd_of_isAddCyclic`, `AddGroup.card_connectedGcdDivisors`, `AddGroup.card_connectedGcdDivisors_72` |
| [`OrbitDiameter.lean`](Papers/arxiv_2601_10830/OrbitDiameter.lean) | Orbit-tree separation, Definition 3.8 ($p^a \parallel n$), nilpotency index, root distances (Theorem 3.7) | `SimpleGraph.Iso.diam_eq`, `SimpleGraph.diam_completeBipartiteGraph_fin_one`, `SimpleGraph.orbitGraph_dist_eq_add_of_penultimate_ne`, `ExactPrimePowDvd`, `powNilIndex`, `ZMod.dist_mGraph_zero_eq_least`, `ZMod.dist_mGraph_one_and_neg_one_zero`, `ZMod.diam_mGraph_le_two_mul_powNilIndex` |
| [`CyclicDiameter.lean`](Papers/arxiv_2601_10830/CyclicDiameter.lean) | Section 3 cyclic diameters (Theorem 3.9, Corollary 3.10, Theorem 3.11, Theorem 3.12, Example 3.13, Example 3.19 $n = 72$ diams, Theorem 3.14) | `ZMod.diam_mGraph_eq_one_of_eq_two`, `ZMod.diam_mGraph_of_even_two_mul_eq_prev`, `ZMod.diam_mGraph_of_even_two_mul_eq_zero`, `ZMod.diam_mGraph_mem_triple`, `ZMod.diam_mGraph_of_greatest_pow_dvd`, `ZMod.diam_mGraph_eq_two_iff`, `AddGroup.diam_mGraph_eq_two_iff_of_isAddCyclic`, `ZMod.diam_mGraph_zmod_72_values`, `AddGroup.exists_connected_isAddCyclic_mGraph_diam_eq` |
| [`TreeRealization.lean`](Papers/arxiv_2601_10830/TreeRealization.lean) | Section 3 tree realizations (Theorems 3.15, 3.16, and 3.17) | `SimpleGraph.isTree_iso_mGraph_of_degree_eq`, `SimpleGraph.not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one`, `SimpleGraph.not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three`, `SimpleGraph.isTree_iso_mGraph_two_mul_sq` |
| [`ProductAbelian.lean`](Papers/arxiv_2601_10830/ProductAbelian.lean) | Section 4 non-cyclic graphs (Theorem 4.1, Definition 4.2 `PG` connectedness, Remark 4.3, Theorem 4.4, Lemma 4.5, Theorem 4.6) | `AddCommGroup.not_isAddCyclic_pi_zmod`, `AddCommGroup.degree_mGraph_pi_zmod_zero`, `AddCommGroup.card_degree_eq_succ_prod_pi_zmod`, `AddCommGroup.isTree_mGraph_pi_zmod`, `AddCommGroup.connected_prodMGraph`, `AddCommGroup.exists_invariantFactors_chain_of_not_isAddCyclic`, `AddCommGroup.mGraph_iso_gcd_and_prodMGraph`, `Nat.gcd_dvd_gcd_and_powNilIndex_le`, `AddCommGroup.diam_prodMGraph`, `AddCommGroup.diam_mGraph_noncyclic` |
| [`ExamplesAndErrata.lean`](Papers/arxiv_2601_10830/ExamplesAndErrata.lean) | Corollary 3.5(1), Examples 4.7–4.9, concrete tree checks | `ZMod.two_le_degree_mGraph_zero`, `AddCommGroup.example_zmod_4_8_72_k_6`, `AddCommGroup.example_zmod_8_16_k_2`, `AddCommGroup.example_zmod_4_128_k_4`, `SimpleGraph.tree1_example_zmod_9`, `SimpleGraph.noTree_example_fin_24`, `SimpleGraph.tree2_example_zmod_32` |

The canonical invariant-factor decomposition for finite abelian groups used in Section 4 is developed in `PaperLib.GroupTheory.FiniteAbelian.InvariantFactors`.

## Formalization Notes

The following notes document statement refinements, sharp repairs, and typographical clarifications identified when formalizing Ayman Badawi, *On the $m$-graph of a finite Abelian Group* (`arXiv:2601.10830`, `Badawi_m_graph_finite_abelian_group.tex`). Every item below is accompanied by a compiling Lean counterexample satisfying all standing hypotheses of the paper alongside the corresponding repaired theorem inside `namespace Papers.arxiv_2601_10830`.

### 1. Example 3.2 (`Badawi_m_graph_finite_abelian_group.tex:125`, `arXiv:2601.10830`)

- **Source statement**: For $H = \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ and $m = 2$, states $\deg(0, 2) = 4$.
- **Statement refinement**: In $2\text{-}G(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z})$, the vertex $(0, 2)$ is adjacent both to $(0, 0)$ (since $2 \cdot (0, 2) = (0, 0)$) and to the four solutions $(0, 1), (0, 3), (1, 1), (1, 3)$ of $2X = (0, 2)$, so its degree is $5$ (which still confirms $\deg(0, 2) \ne k + 1 = 3$).
- **Lean witness**: `Papers.arxiv_2601_10830.ZMod.degree_mGraph_zmod_two_prod_zmod_four_zero_two` in [`CyclicDegreeTree.lean`](Papers/arxiv_2601_10830/CyclicDegreeTree.lean).

### 2. Proof of Theorem 3.6 (`Badawi_m_graph_finite_abelian_group.tex:165`, `arXiv:2601.10830`)

- **Source construction**: Defines $f(0) = 0$, $f(a) = a$, and $f(k^i a) = m^i a$ for nonzero $a \in \mathbb{Z}/n\mathbb{Z}$ with $k \nmid a$.
- **Proof refinement and repair**: Distinct orbits can coalesce at a common multiple of $k$, so the assignment depends on the choice of $(a, i)$. For $n = 54$, $m = 12$, and $k = \gcd(12, 54) = 6$, we have $6 \nmid 15$, $6 \nmid 1$, and $6 \cdot 15 = 36 = 6^2 \cdot 1$ in $\mathbb{Z}/54\mathbb{Z}$, whereas $12 \cdot 15 = 18 \ne 36 = 12^2 \cdot 1$. The theorem statement holds as written and is established via a well-defined orbit-preserving bijection.
- **Lean witness and repair**: `Papers.arxiv_2601_10830.ZMod.tciso_paper_formula_ill_defined` witnesses the orbit-representation ambiguity, while `Papers.arxiv_2601_10830.ZMod.exists_equiv_nsmul_gcd_comm` together with `Papers.arxiv_2601_10830.AddGroup.mGraph_iso_gcd_of_isAddCyclic` in [`CyclicDegreeTree.lean`](Papers/arxiv_2601_10830/CyclicDegreeTree.lean) proves the theorem.

### 3. Theorem 3.9(7)(b), Corollary 3.10(3)–(4), and Proof of Theorem 3.9(6) (`Badawi_m_graph_finite_abelian_group.tex:192–193, 207, 226–227`, `arXiv:2601.10830`)

- **Source statement**: Characterizes $\mathrm{diam} = 2w - 1$ by "$n$ is even, $2k^{w-1} = 0$ in $\mathbb{Z}/n\mathbb{Z}$, and $k \ne 2$" and $\mathrm{diam} = 2(w - 1)$ by "$n$ is even and $k = 2$".
- **Statement refinement and sharp repair**: When $n$ is even, $k \ne n$, $k \ne 2$, and $2k^{w-1} = 0$ in $\mathbb{Z}/n\mathbb{Z}$, it can also happen that $2k^{w-2} = k^{w-1}$ in $\mathbb{Z}/n\mathbb{Z}$, causing the paths from $1$ and $-1$ (hence $2$) to merge at $k^{w-1}$ and giving diameter $2(w - 1)$ rather than $2w - 1$. Specifically, for $n = 24$ and $m = k = 6$, we have $w = 3$, $2 \cdot 6^2 \equiv 0 \pmod{24}$, $k \ne 2$, and $2 \cdot 6^1 \equiv 12 \equiv 6^2 \pmod{24}$, so $\mathrm{diam}(6\text{-}G(\mathbb{Z}/24\mathbb{Z})) = 4 = 2(3 - 1) \ne 5$. Adding the side condition $2k^{w-2} \ne k^{w-1}$ in $\mathbb{Z}/n\mathbb{Z}$ for $\mathrm{diam} = 2w - 1$ (and including the $2k^{w-2} = k^{w-1}$ branch in $\mathrm{diam} = 2(w - 1)$) gives the sharp characterizations.
- **Additional proof clarification (Theorem 3.9(6), `Badawi_m_graph_finite_abelian_group.tex:207`)**: The proof invokes part (5) by stating that any odd integer $n$ has a prime factor $p$ with $p^2 \mid n$, which does not hold for squarefree odd $n$ (such as $n = 3$); the theorem statement itself holds for every odd $n \ge 2$ and is proved directly in full generality.
- **Lean witness and repairs**: `Papers.arxiv_2601_10830.ZMod.dim0_7b_counterexample_zmod_24`, together with the repaired characterizations `Papers.arxiv_2601_10830.ZMod.diam_mGraph_of_even_two_mul_eq_zero`, `Papers.arxiv_2601_10830.ZMod.diam_mGraph_of_even_two_mul_eq_prev`, `Papers.arxiv_2601_10830.ZMod.diam_mGraph_eq_two_mul_sub_one_iff`, `Papers.arxiv_2601_10830.ZMod.diam_mGraph_eq_two_mul_sub_two_iff`, and `Papers.arxiv_2601_10830.ZMod.diam_mGraph_of_odd` in [`CyclicDiameter.lean`](Papers/arxiv_2601_10830/CyclicDiameter.lean).

### 4. Theorem 3.11 (`Badawi_m_graph_finite_abelian_group.tex:231–238`, `arXiv:2601.10830`)

- **Source statement**: Defines $i$ as the "least" positive integer such that $k^i \mid n$, writes $n = q k^i$ with $1 \le q < k$, and concludes $w = i$ ($q = 1$), $w = i + 1$ ($q \ne 1$), and the corresponding diameter formulas (2)–(5).
- **Statement refinements and sharp repairs**:
  1. Choosing the *least* $i \ge 1$ does not guarantee $q < k$ when $k^2 \mid n$: for $n = 16, k = 2$, the least $i$ is $1$, yielding $q = 8 \ge 2 = k$.
  2. Even using the *greatest* positive integer $i \ge 1$ with $k^i \mid n$, the quotient $q = n / k^i$ need not satisfy $q < k$: for $n = 48, k = 6$, the greatest $i$ is $1$ and $q = 8 \ge 6$.
  3. Even with greatest $i$ and $1 \le q < k$, when $q \nmid k$ both $w = i + 1$ (part 1) and $\mathrm{diam} = 2w$ (part 5) can fail: at $n = 24, k = 6$, $i = 1$ and $q = 4 < 6$, yet $w = 3 \ne i + 1 = 2$ and $\mathrm{diam} = 4 \ne 2w = 6$; at $n = 96, k = 12$, $i = 1$ and $q = 8 < 12$, yet $w = 3 \ne 2$ and $\mathrm{diam} = 5$ differs from both $2w = 6$ and $2(i + 1) = 4$. Taking $i$ to be the greatest positive integer with $k^i \mid n$ and requiring $q \mid k$ (with $1 \le q < k$) yields the sharp theorem.
- **Lean witnesses and repairs**: `Papers.arxiv_2601_10830.ZMod.cdim_counterexample_zmod_16`, `Papers.arxiv_2601_10830.ZMod.cdim_counterexample_zmod_48`, `Papers.arxiv_2601_10830.ZMod.cdim_counterexample_zmod_24`, and `Papers.arxiv_2601_10830.ZMod.cdim_counterexample_zmod_96`, with repaired theorems `Papers.arxiv_2601_10830.ZMod.powNilIndex_of_greatest_pow_dvd` and `Papers.arxiv_2601_10830.ZMod.diam_mGraph_of_greatest_pow_dvd` in [`CyclicDiameter.lean`](Papers/arxiv_2601_10830/CyclicDiameter.lean).

### 5. Example 3.19 ($n = 72$, `Badawi_m_graph_finite_abelian_group.tex:300`, `arXiv:2601.10830`)

- **Source statement**: After "Let $k = 6$. Since $n = 72 = 2k^2$", writes $\mathrm{diam}(18\text{-}G(Z_{72})) = 5$.
- **Typographical clarification**: $18\text{-}G(Z_{72})$ here is a typographical slip for $6\text{-}G(Z_{72})$: as computed earlier in the same example, $\mathrm{diam}(18\text{-}G(\mathbb{Z}/72\mathbb{Z})) = 4$, whereas $\mathrm{diam}(6\text{-}G(\mathbb{Z}/72\mathbb{Z})) = 5$.
- **Lean witness**: `Papers.arxiv_2601_10830.ZMod.diam_mGraph_zmod_72_values` in [`CyclicDiameter.lean`](Papers/arxiv_2601_10830/CyclicDiameter.lean).

### 6. Theorem 3.15 (`Badawi_m_graph_finite_abelian_group.tex:273`, `arXiv:2601.10830`)

- **Source statement**: Assumes the root $v_0$ is "not adjacent to every vertex of degree $1$".
- **Statement refinement and sharp repair**: The proof requires $v_0$ to have *no* neighbor of degree $1$ (equivalently, every neighbor of $v_0$ has degree $d + 2$). With $d = 3$, there is a $16$-vertex tree whose root $v_0$ has degree $3$ (adjacent to two leaves and one endpoint of a $3$-vertex path of degree-$5$ vertices) so that $v_0$ is not adjacent to every leaf, yet $\mathrm{diam}(T) \ge 5 \ne 4$ and $T \not\cong 4\text{-}G(\mathbb{Z}/16\mathbb{Z})$. Requiring every neighbor of $v_0$ to have degree $d + 2$ yields the sharp realization theorem.
- **Lean witness and repair**: `Papers.arxiv_2601_10830.SimpleGraph.tree1_counterexample_fin_16` and the repaired theorem `Papers.arxiv_2601_10830.SimpleGraph.isTree_iso_mGraph_of_degree_eq` in [`TreeRealization.lean`](Papers/arxiv_2601_10830/TreeRealization.lean).

### 7. Theorem 3.16 (`Badawi_m_graph_finite_abelian_group.tex:281`, `arXiv:2601.10830`)

- **Source statement**: For a tree $T$ with $|V| = 2^d b$ ($d \ge 1$ odd, $b \ge 3$ odd) and a root vertex $v_0$ of degree $2^d - 1$, asserts that $T$ cannot be represented as $m\text{-}G(H)$ for a cyclic group $H$ and $m \ge 2$.
- **Statement refinement and sharp repairs**: An unrooted graph isomorphism $T \cong m\text{-}G(H)$ need not map $v_0$ to $0 \in H$; without either restricting to isomorphisms mapping $v_0 \mapsto 0$ or assuming $3 \le d$ and that $T$ has no vertex of degree $2^d - 3$, another vertex (or a leaf when $d = 1$) can play the role of $0$:
  - For $d = 1, b = 3$, $6\text{-}G(\mathbb{Z}/6\mathbb{Z})$ is a tree on $6 = 2^1 \cdot 3$ vertices in which vertex $1$ has degree $1 = 2^1 - 1$.
  - For $d = 3, b = 3$, $6\text{-}G(\mathbb{Z}/24\mathbb{Z})$ is a tree on $24 = 2^3 \cdot 3$ vertices in which vertex $6$ has degree $7 = 2^3 - 1$ (while $0$ has degree $5 = 2^3 - 3$).
- **Lean witnesses and repairs**: `Papers.arxiv_2601_10830.ZMod.noTree_counterexample_d1_zmod_6`, `Papers.arxiv_2601_10830.ZMod.noTree_counterexample_d3_zmod_24`, the rooted repair `Papers.arxiv_2601_10830.SimpleGraph.not_exists_iso_mGraph_zero_of_degree_two_pow_sub_one`, and the unrooted repair `Papers.arxiv_2601_10830.SimpleGraph.not_exists_iso_mGraph_of_three_le_of_no_deg_sub_three` in [`TreeRealization.lean`](Papers/arxiv_2601_10830/TreeRealization.lean) (together with the non-vacuity check `Papers.arxiv_2601_10830.SimpleGraph.noTree_example_fin_24` in [`ExamplesAndErrata.lean`](Papers/arxiv_2601_10830/ExamplesAndErrata.lean)).

### 8. Theorem 3.17 (`Badawi_m_graph_finite_abelian_group.tex:290`, `arXiv:2601.10830`)

- **Source statement**: Assumes a vertex $a \in F$ is adjacent to $k$ vertices in $F$, without requiring $a$ to be adjacent to $v_0$.
- **Statement refinement and sharp repair**: Without requiring $v_0$ and $a$ to be adjacent, at $k = 4$ a $32$-vertex tree satisfies all stated degree and neighbor-count conditions while $a$ is adjacent to a neighbor of $v_0$ rather than to $v_0$, yielding $\mathrm{diam}(T) \ge 6 \ne 5$ and $T \not\cong 4\text{-}G(\mathbb{Z}/32\mathbb{Z})$. Requiring $v_0$ and $a$ to be adjacent yields the sharp result.
- **Lean witness and repair**: `Papers.arxiv_2601_10830.SimpleGraph.tree2_counterexample_fin_32` and the repaired theorem `Papers.arxiv_2601_10830.SimpleGraph.isTree_iso_mGraph_two_mul_sq` in [`TreeRealization.lean`](Papers/arxiv_2601_10830/TreeRealization.lean).

### 9. Theorem 4.1 (`Badawi_m_graph_finite_abelian_group.tex:311, 317–318`, `arXiv:2601.10830`)

- **Source statement**: Sets $n_j = q_j k d_j$ for $k = \gcd(n, m)$ and $d_j = \gcd(m, n_j)$, and counts $q_1 \cdots q_i - 1$ vertices of degree $d_1 \cdots d_i + 1$ and $n - q_1 \cdots q_i$ vertices of degree $1$.
- **Typographical clarification and repair**: The extra factor $k$ in $n_j = q_j k d_j$ is spurious; the actual quotients are $q_j = n_j / d_j$. On $\mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ with $m = 2$, $n_j = q_j k d_j$ forces $q_1 = q_2 = 1$ (predicting $0$ degree-$5$ and $15$ degree-$1$ vertices versus the actual counts $3$ and $12$), and on $n = (4, 8, 72)$ with $m = 6$, $k d_1 = 12 \nmid 4$ so no integer $q_1$ satisfies $4 = q_1 k d_1$. Defining $q_j = n_j / d_j$ yields the exact counts.
- **Lean witnesses and repairs**: `Papers.arxiv_2601_10830.AddCommGroup.t5_counterexample_zmod_4_4_2` and `Papers.arxiv_2601_10830.AddCommGroup.t5_nonexistent_q_zmod_4_8_72`, together with `Papers.arxiv_2601_10830.AddCommGroup.card_degree_eq_succ_prod_pi_zmod` and `Papers.arxiv_2601_10830.AddCommGroup.card_degree_eq_one_pi_zmod` in [`ProductAbelian.lean`](Papers/arxiv_2601_10830/ProductAbelian.lean).

### 10. Theorems 4.4 and 4.6 (`Badawi_m_graph_finite_abelian_group.tex:353, 365, 370, 389`, `arXiv:2601.10830`)

- **Source statements**:
  1. Both Theorem 4.4 (`Badawi_m_graph_finite_abelian_group.tex:353`) and Theorem 4.6 (`Badawi_m_graph_finite_abelian_group.tex:365`) write "every prime factor of $m$ is a prime factor of $n$" rather than "every prime factor of $n$ is a prime factor of $m$" (and write $n_j$ for $m_j$ in $d_j = \gcd(m, n_j)$).
  2. Theorem 4.6(1) (`Badawi_m_graph_finite_abelian_group.tex:370`) states that if $w_{i-1} = w_i$ or $\mathrm{diam}(d_i\text{-}G(Z_{m_i})) = 2 w_i$, then the diameter equals $w_{i-1} + w_i = 2 w_i$.
  3. Line 389 (`Badawi_m_graph_finite_abelian_group.tex:389`, Example 4.9, $H = \mathbb{Z}/4\mathbb{Z} \oplus \mathbb{Z}/128\mathbb{Z}$, $i = 2$) writes `≠ 2w_3` for `≠ 2w_2`.
- **Statement refinements and sharp repairs**:
  1. With the reversed prime condition on $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z}$ ($n = 12$): at $m = 4$, every prime factor of $4$ divides $12$, yet every vertex in $4\text{-}G(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z})$ has degree $\le 3$ whereas $(0, 2)$ has degree $4$ in $(2, 2)\text{-}PG(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z})$, so the graphs are not isomorphic; at $m = 2$, $6 \nmid 2^w$ for all $w \ge 1$ and $2\text{-}G(\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/6\mathbb{Z})$ is disconnected. Requiring every prime factor of $n$ to divide $m$ (with $d_j = \gcd(m, m_j)$) restores both theorems.
  2. When $w_{i-1} < w_i$ and $\mathrm{diam}(d_i\text{-}G(Z_{m_i})) = 2w_i$, the diameter is $2 w_i$ rather than $w_{i-1} + w_i$. On $\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z}$ with $m = 3$, the invariant factors are $[3, 9]$, $d_1 = d_2 = 3$, $w_1 = 1$, $w_2 = 2$, and $\mathrm{diam}(3\text{-}G(\mathbb{Z}/9\mathbb{Z})) = \mathrm{diam}(3\text{-}G(\mathbb{Z}/3\mathbb{Z} \times \mathbb{Z}/9\mathbb{Z})) = 4 = 2w_2 \ne 3 = w_1 + w_2$.
- **Lean witnesses and repairs**: `Papers.arxiv_2601_10830.AddCommGroup.tnciso_counterexample_zmod_2_6_4`, `Papers.arxiv_2601_10830.AddCommGroup.ncdim_counterexample_zmod_2_6_2`, and `Papers.arxiv_2601_10830.AddCommGroup.ncdim_part1_sum_counterexample`, together with the repaired theorems `Papers.arxiv_2601_10830.AddCommGroup.mGraph_iso_gcd_and_prodMGraph` and `Papers.arxiv_2601_10830.AddCommGroup.diam_mGraph_noncyclic` in [`ProductAbelian.lean`](Papers/arxiv_2601_10830/ProductAbelian.lean).
