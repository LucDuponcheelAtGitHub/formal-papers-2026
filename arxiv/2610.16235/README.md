# Subgroup Perfect Codes in Bi-Cayley Graphs

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Subgroup Perfect Codes in Bi-Cayley Graphs* by Masoumeh Koohestani,
Nasrin Soltankhah, and Mohsen Ghasemi (`arXiv:2610.16235v1`).

## Formalization Notes

During formalization of `arXiv:2610.16235v1` (`subgroupPerfectCodesBi-CayleyGraphs.tex`), five
statements required additional disjointness, coset-symmetry, Hall $2'$-cardinality, or
empty-cross-set hypotheses: Corollary 2.3, Theorem 3.5, Claim 3.10, Theorem 3.13, and the final
sentence of Example 3.17. Below we document each item together with the corresponding
machine-checked finite-group counterexamples (satisfying all standing paper assumptions) and sharp
amended statements in `namespace Papers.arxiv_2610_16235` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

---

### 1. Corollary 2.3 (`subgroupPerfectCodesBi-CayleyGraphs.tex:174-176`)

- **Compiled statement**: For a bi-Cayley graph $\Gamma = \mathrm{BC}(G; R, L, S)$ ($R = R^{-1}$,
  $L = L^{-1}$, $1_G \notin R \cup L$) and a subgroup $H \le G$, $H_0 \cup H_1$ is a perfect code in
  $\Gamma$ if and only if both $R \cup S^{-1} \cup \{1_G\}$ and $L \cup S \cup \{1_G\}$ are left
  transversals of $H$ in $G$. (Line 173 also contains a minor typographical self-reference citing
  "Lemma 2.3" in place of Lemma 2.2.)
- **Note**: Set union collapses overlapping elements between $R$, $S^{-1}$, and $\{1_G\}$
  (and between $L$, $S$, and $\{1_G\}$). Whereas $1_G \notin R \cup L$ is a standing bi-Cayley
  hypothesis, $1_G \notin S$, $R \cap S^{-1} = \emptyset$, and $L \cap S = \emptyset$ are not:
  if $s \in R \cap S^{-1}$ (or $1_G \in S$), then $R \cup S^{-1} \cup \{1_G\}$ can have size
  $[G : H]$ and form a left transversal of $H$ in $G$ even though vertices in $(s H)_0$ have two
  neighbors in $H_0 \cup H_1$ (one in $H_0$ via $R$ and one in $H_1$ via $S^{-1}$).
- **Lean counterexamples** (`Papers/arxiv_2610_16235/Preliminaries.lean`):
  - `Papers.arxiv_2610_16235.not_isPerfectCode_biCayley_zmod_two_overlap`: on
    $G = \mathbb{Z}/2\mathbb{Z}$ (`Multiplicative (ZMod 2)`) with $H = \{1_G\}$ and
    $R = L = S = \{g\}$ ($g \ne 1_G$), all standing bi-Cayley hypotheses hold,
    $\mathrm{BC}(G; R, L, S)$ is connected, $1_G \notin S$, and both $R \cup S^{-1} \cup \{1_G\}$
    and $L \cup S \cup \{1_G\}$ are left transversals of $H$ in $G$, yet $H_0 \cup H_1$ is not a
    perfect code.
  - `Papers.arxiv_2610_16235.not_isPerfectCode_biCayley_dihedral_three_overlap`: non-abelian
    connected counterexample on $D_6$ (`DihedralGroup 3`) with $H = \langle \mathrm{sr}\ 0 \rangle$,
    $R = L = \{\mathrm{sr}\ 1\}$, and $S = \{\mathrm{sr}\ 1, \mathrm{sr}\ 2\}$ ($1 \notin S$),
    where both unions are left complements of $H$ in $D_6$, yet $H_0 \cup H_1$ fails to be a
    perfect code.
- **Amended statements** (`Papers/arxiv_2610_16235/Preliminaries.lean`):
  - `Papers.arxiv_2610_16235.isPerfectCode_biCayley_diag_iff`: proves that $H_0 \cup H_1$ is a
    perfect code in $\mathrm{BC}(G; R, L, S)$ if and only if $1_G \notin S$,
    $\mathrm{Disjoint}\ R\ S^{-1}$, $\mathrm{Disjoint}\ L\ S$, and both
    $R \cup S^{-1} \cup \{1_G\}$ and $L \cup S \cup \{1_G\}$ are left transversals of $H$ in $G$.
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_diag_iff`: proves the corresponding
    group-level equivalence for `IsBiCayleyPerfectCode (H : Set G) (H : Set G)`.

---

### 2. Theorem 3.5 (`subgroupPerfectCodesBi-CayleyGraphs.tex:206-254`)

- **Compiled statement**: Let $H$ and $K$ be normal subgroups of a finite group $G$. Then
  $H_0 \cup K_1$ is a subgroup perfect code of $G$ if and only if Property 3.4 (lines 207–212)
  holds:
  $$\forall g_i \in (G_0 \cup G_1) \setminus ((S^{-1} * K)_0 \cup (S * H)_1),\quad (g^2)_i \in C
  \implies \exists x_i \in C,\ (g x)^2 = 1_G.$$
- **Note**: First, Property 3.4 depends on a parameter $S \in \mathcal{S}$ that is left
  unquantified in Theorem 3.5 (lines 213–216). Second, even for a fixed $S \in \mathcal{S}$,
  constructing inverse-closed left transversals $R$ of $H$ in $G \setminus (S^{-1} * K)$ and $L$ of
  $K$ in $G \setminus (S * H)$ by pairing non-involutive cosets $y H, y^{-1} H$ (lines 232–239 and
  244–251) requires the complements $G \setminus (S^{-1} * K)$ and $G \setminus (S * H)$ to be
  stable under inversion — equivalently, $(S^{-1} K)^{-1} = S^{-1} K$ and $(S H)^{-1} = S H$.
  Moreover, for normal subgroups $H, K \trianglelefteq G$, any bi-Cayley perfect code $H_0 \cup K_1$
  in $\mathrm{BC}(G; R, L, S)$ satisfies both $S^{-1} K = S H$ and $(S H)^{-1} = S H$
  (`Papers.arxiv_2610_16235.inv_mul_eq_mul_of_isPerfectCode_biCayley_normal`), which forces
  $S = \emptyset$ whenever $|H| \ne |K|$
  (`Papers.arxiv_2610_16235.eq_empty_of_isPerfectCode_biCayley_normal_of_card_ne`). Neither
  identity follows from $S \in \mathcal{S}$ and Property 3.4 alone, so none of the three natural
  quantifications over $S \in \mathcal{S}$ yields an equivalence without those symmetry conditions:
  - *Fixed $S \in \mathcal{S}$*: fails when $(S H)^{-1} \ne S H$.
  - *Existential $\exists S \in \mathcal{S}$*: fails when $|H| \ne |K|$ and an asymmetric
    $S \in \mathcal{S}$ absorbs the offending involutive cosets.
  - *Universal $\forall S \in \mathcal{S}$ (or fixed $S = \emptyset$)*: fails when $H_0 \cup K_1$
    is a perfect code via a nonempty $S \in \mathcal{S}$ but fails Property 3.4 at $S = \emptyset$.
- **Lean counterexamples** (`Papers/arxiv_2610_16235/NormalSubgroups.lean`):
  - `Papers.arxiv_2610_16235.not_exists_isPerfectCode_biCayley_zmod_three_fixed_s`: on
    $G = \mathbb{Z}/3\mathbb{Z}$ with $H = K = \{1_G\}$ and $S = \{a\} \in \mathcal{S}$
    ($o(a) = 3$), Property 3.4 holds, yet no inverse-closed $R, L$ with $1_G \notin R \cup L$ make
    $H_0 \cup K_1$ a perfect code in $\mathrm{BC}(G; R, L, S)$.
  - `Papers.arxiv_2610_16235.exists_admissible_normalSquareProperty_and_not_isBiCayleyPerfectCode_zmod_twelve`:
    on $G = \mathbb{Z}/12\mathbb{Z}$ with $H = \langle 6 \rangle$, $K = \langle 4 \rangle$, and
    $S = \{3, 1\} \in \mathcal{S}$, Property 3.4 holds, yet $H_0 \cup K_1$ is not a perfect code in
    any bi-Cayley graph over $G$.
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_and_not_normalSquareProperty_empty_zmod_four_prod`:
    on $G = (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ with $H = K = \langle a^2
    \rangle$, $H_0 \cup H_1$ is a subgroup perfect code of $G$ (in a connected bi-Cayley graph),
    yet Property 3.4 fails at $S = \emptyset \in \mathcal{S}$.
- **Amended statements** (`Papers/arxiv_2610_16235/NormalSubgroups.lean`):
  - `Papers.arxiv_2610_16235.exists_isPerfectCode_biCayley_normal_iff`: for fixed $S \subseteq G$
    and normal subgroups $H, K \trianglelefteq G$, there exist $R, L$ with $R^{-1} = R$,
    $L^{-1} = L$, and $1_G \notin R \cup L$ such that $H_0 \cup K_1$ is a perfect code in
    $\mathrm{BC}(G; R, L, S)$ if and only if $S \in \mathcal{S}$, $S^{-1} K = S H$,
    $(S H)^{-1} = S H$, and Property 3.4 holds for $(H, K, S)$.
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_normal_iff`: $H_0 \cup K_1$ is a subgroup
    perfect code of $G$ if and only if such an $S \in \mathcal{S}$ exists.
  - `Papers.arxiv_2610_16235.exists_isPerfectCode_biCayley_empty_normal_iff`: at $S = \emptyset$,
    the symmetry conditions hold automatically and Property 3.4 at $\emptyset$ is necessary and
    sufficient for an empty-cross-set bi-Cayley perfect code.

---

### 3. Claim 3.10 (`subgroupPerfectCodesBi-CayleyGraphs.tex:294-301`)

- **Compiled statement**: For a finite abelian group $G$ with Sylow $2$-subgroup $P$, a subgroup
  $H \le G$, and a subset $S \subseteq G$, $P \cap (S * H) \subseteq (S \cap P) * (H \cap P)$.
- **Note**: Decomposing $G = P \times Q$ where $Q$ is the Hall $2'$-subgroup of $G$, an
  element $x = s h \in P$ with $s = s_p s_q \in S$ and $h = h_p h_q \in H$ satisfies
  $s_q h_q = 1_G$ (lines 299–300), which gives $s_p = s h_q \in (S \cdot (H \cap Q)) \cap P$ rather
  than $s_p \in S \cap P$ whenever $h_q \ne 1_G$.
- **Lean counterexample** (`Papers/arxiv_2610_16235/Sylow.lean`):
  - `Papers.arxiv_2610_16235.not_subset_mul_inter_sylow_of_isPerfectCode_biCayley_zmod_four_prod_three`:
    on $G = (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$ with
    $P = (\mathbb{Z}/4\mathbb{Z}) \times \{0\}$, $H = \{0\} \times (\mathbb{Z}/3\mathbb{Z})$,
    $R = L = \{(1, 1), (3, 2)\}$, and $S = \{(2, 1)\}$, $\mathrm{BC}(G; R, L, S)$ is a connected
    bi-Cayley graph admitting $H_0 \cup H_1$ as a subgroup perfect code, yet $S \cap P = \emptyset$
    while $P \cap (S * H) = \{(2, 0)\} \ne \emptyset$.
- **Amended statements** (`Papers/arxiv_2610_16235/Sylow.lean`):
  - `Papers.arxiv_2610_16235.inter_sylow_mul_eq` and
    `Papers.arxiv_2610_16235.isLeftTransversalIn_inter_sylow_mul`: prove the exact identity
    $P \cap (S * H) = ((S \cdot (H \cap Q)) \cap P) * (H \cap P)$ and show that
    $(S \cdot (H \cap Q)) \cap P$ is a left transversal of $H \cap P$ in $P \cap (S * H)$ whenever
    $S$ is a left transversal of $H$ in $S H$.
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_subgroupOf_sylow`: proves Lemma 3.11
    (lines 302–314) unconditionally as stated in the paper via the cross-covered set
    characterization
    `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_normal_iff_exists_crossSet`.

---

### 4. Theorem 3.13 (`subgroupPerfectCodesBi-CayleyGraphs.tex:363-380`)

- **Compiled statement**: Let $G$ be a finite abelian group with Sylow $2$-subgroup $P$, and let
  $H \le K \le G$. Then $H_0 \cup K_1$ is a subgroup perfect code of $G$ if and only if
  $(H \cap P)_0 \cup (K \cap P)_1$ is a subgroup perfect code of $P$.
- **Note**: Necessity holds unconditionally by Lemma 3.11, but under $H \le K$ alone,
  sufficiency fails when $H \cap Q < K \cap Q$ (where $Q$ is the Hall $2'$-subgroup of $G$). When
  $|H \cap P| = |K \cap P|$ and $(H \cap P)_0 \cup (K \cap P)_1$ is a subgroup perfect code of $P$
  requiring a nonempty cross-connection set $S_p \subseteq P$, strict containment
  $H \cap Q < K \cap Q$ forces $|H| < |K|$, which implies $S = \emptyset$ in every bi-Cayley
  perfect-code realization of $H_0 \cup K_1$ over $G$; at $S = \emptyset$, the square criterion on
  $P$ fails. (In line 377 of the proof, lifting $S_p \subseteq P$ without matching the Hall
  $2'$-parts violates $S^{-1} K = S H$.)
- **Lean counterexamples** (`Papers/arxiv_2610_16235/Sylow.lean`):
  - `Papers.arxiv_2610_16235.not_isBiCayleyPerfectCode_of_sylow_le_zmod_twelve`: on
    $G = \mathbb{Z}/12\mathbb{Z}$ with $P = \langle 3 \rangle \cong \mathbb{Z}/4\mathbb{Z}$,
    $H = \langle 6 \rangle$ ($|H| = 2$), and $K = \langle 2 \rangle$ ($|K| = 6$), $H \le K$ and
    $H \cap P = K \cap P = \langle 6 \rangle$ is a subgroup perfect code of $P$ (via $S_p = \{3\}$),
    yet $H_0 \cup K_1$ is not a subgroup perfect code of $G$.
  - `Papers.arxiv_2610_16235.not_isBiCayleyPerfectCode_of_connected_sylow_le`: on
    $G = (\mathbb{Z}/8\mathbb{Z}) \times (\mathbb{Z}/3\mathbb{Z})$ with $H = \langle (4, 0) \rangle$
    and $K = \langle (4, 0), (0, 1) \rangle$, $H \le K$ and $(H \cap P)_0 \cup (K \cap P)_1$ is a
    perfect code in a **connected** bi-Cayley graph over $P$, yet $H_0 \cup K_1$ is not a subgroup
    perfect code of $G$.
- **Amended statements** (`Papers/arxiv_2610_16235/Sylow.lean`):
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq`: proves the
    equivalence under $|H \cap Q| = |K \cap Q|$ (without even requiring $H \le K$).
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_iff_sylow_of_le_of_inf_hall_eq`: proves the
    equivalence under $H \le K$ and $K \cap Q \le H$.
  - `Papers.arxiv_2610_16235.isBiCayleyPerfectCode_abelian_iff_sylow`: proves the unconditional
    characterization for arbitrary subgroups $H, K \le G$: when $|H \cap Q| = |K \cap Q|$,
    $H_0 \cup K_1$ is a subgroup perfect code of $G$ iff $(H \cap P)_0 \cup (K \cap P)_1$ is a
    subgroup perfect code of $P$; otherwise, $H_0 \cup K_1$ is a subgroup perfect code of $G$ iff
    $(H \cap P)_0 \cup (K \cap P)_1$ is a perfect code in an empty-cross-set bi-Cayley graph over
    $P$.

---

### 5. Example 3.17 (`subgroupPerfectCodesBi-CayleyGraphs.tex:416-423`)

- **Compiled statement**: On $G = \langle a \rangle \times \langle b \rangle \cong
  (\mathbb{Z}/4\mathbb{Z}) \times (\mathbb{Z}/4\mathbb{Z})$ with $H = \langle a, b^2 \rangle$, $H$
  projects onto $\langle a \rangle$, yet for $g = b$ one has $g^2 = b^2 \in H$ and $(g h)^2 =
  a^{2i} b^2 \ne 1_G$ for every $h \in H$; line 422 concludes from Theorem 3.5 that "$H$ cannot be a
  perfect code in any bi-Cayley graph."
- **Note**: The calculation $(b h)^2 \ne 1_G$ shows that Property 3.4 fails at
  $S = \emptyset$, which validly demonstrates that the projection condition of Lemma 3.16
  is not sufficient for empty-cross-set bi-Cayley graphs
  $\mathrm{BC}(G; R, L, \emptyset)$. However, because Theorem 3.5 depends on the choice of
  cross-connection set $S \in \mathcal{S}$, the final sentence on line 422 does not hold for
  nonempty $S$: choosing $S = \{b\}$ places $b_0 \in (S^{-1} * H)_0$ and $b_1 \in (S * H)_1$ (since
  $b^{-1} = b \cdot (b^2) \in S H$ and $b \in S H$), so $H_0 \cup H_1$ is a perfect code in
  $\mathrm{BC}(G; \emptyset, \emptyset, \{b\})$.
- **Lean formalization** (`Papers/arxiv_2610_16235/Abelian.lean`):
  - `Papers.arxiv_2610_16235.surjective_directFactorProj_and_not_isPerfectCode_biCayley_empty_zmod_four_prod`:
    verifies that $H = \langle a, b^2 \rangle$ projects surjectively onto $\langle a \rangle$ and
    cannot be a perfect code in any empty-cross-set bi-Cayley graph $\mathrm{BC}(G; R, L,
    \emptyset)$.
  - `Papers.arxiv_2610_16235.isPerfectCode_biCayley_closure_zmod_four_prod`: proves that
    $H_0 \cup H_1$ **is** a subgroup perfect code in the valid bi-Cayley graph
    $\mathrm{BC}(G; \emptyset, \emptyset, \{b\})$ over $(\mathbb{Z}/4\mathbb{Z}) \times
    (\mathbb{Z}/4\mathbb{Z})$.

## Source & Attribution

- **Title**: *Subgroup Perfect Codes in Bi-Cayley Graphs*
- **Author(s)**: Masoumeh Koohestani, Nasrin Soltankhah, Mohsen Ghasemi
- **Copyright**: Copyright © 2026 Masoumeh Koohestani, Nasrin Soltankhah, Mohsen Ghasemi (retained
  under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.16235 (`arXiv:2610.16235v1`, dated 2026-10-12); arXiv
  math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules in `Papers/arxiv_2610_16235/`,
  `Papers/arxiv_2610_16235.lean`, and the [Formalization Notes](#formalization-notes) section are an
  AI-generated mathematical formalization adapted from `arXiv:2610.16235v1`, translating the paper's
  definitions, examples, figures, propositions, lemmas, theorems, and corollaries into Lean 4 and
  supplying verified counterexamples and repaired statements where compiled statements omit
  required hypotheses (see [Formalization Notes](#formalization-notes)). No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical content of `arXiv:2610.16235v1` across Sections 1–3
  (`subgroupPerfectCodesBi-CayleyGraphs.tex`, lines 78–462,
  including Figures 1 and 2 and all numbered and unnumbered claims, definitions, properties,
  examples, propositions, lemmas, theorems, and corollaries; Section 4, lines 463–467, consists
  solely of qualitative concluding remarks and open research directions). Five statement
  discrepancies (Corollary 2.3, Theorem 3.5, Claim 3.10, Theorem 3.13, and the final sentence of
  Example 3.17) are formalized with both finite-group counterexamples and sharp repaired
  characterizations; see [Formalization Notes](#formalization-notes).
- **Prerequisites**: General perfect-code foundations (`SimpleGraph.IsPerfectCode`) in
  `PaperLib/Combinatorics/Domination/PerfectCode.lean`, together with left-Cayley graphs
  (`SimpleGraph.leftCayley`), bi-Cayley graphs (`SimpleGraph.biCayleySum`), and proofs of the cited
  Huang–Xia–Zhou subgroup perfect-code criteria for Cayley graphs over normal subgroups and finite
  abelian Sylow $2$-subgroups in `PaperLib/Combinatorics/SimpleGraph/CayleyPerfectCode.lean`.

## Mathematical Overview

Given a group $G$ and subsets $R, L, S \subseteq G$ satisfying $R = R^{-1}$, $L = L^{-1}$, and
$1_G \notin R \cup L$, the bi-Cayley graph $\mathrm{BC}(G; R, L, S)$ (`SimpleGraph.biCayleySum`) has
vertex set $G_0 \sqcup G_1$ (`G ⊕ G`), intra-copy edges $h g^{-1} \in R$ on $G_0$ and
$h g^{-1} \in L$ on $G_1$, and cross-copy edges $h g^{-1} \in S$ between $g_0 \in G_0$ and
$h_1 \in G_1$. A subset $C \subseteq V(\Gamma)$ is a perfect code (`SimpleGraph.IsPerfectCode`) if
$C$ is an independent set and every vertex outside $C$ has a unique neighbor in $C$. For subgroups
$H, K \le G$, the vertex set $H_0 \cup K_1$
(`Papers.arxiv_2610_16235.biCayleyCode (H : Set G) (K : Set G)`) is a subgroup perfect code of
$G$ (`Papers.arxiv_2610_16235.IsBiCayleyPerfectCode`) if it is a perfect code in some bi-Cayley
graph $\mathrm{BC}(G; R, L, S)$ over $G$.

The formalization establishes:
1. **Left-transversal characterizations (Sections 1–2)**: Neighborhood formulas, closed-ball and
   open-neighborhood vertex partitions, equivalence of bi-Cayley subgroup perfect codes with left
   transversals $R \cup \{1_G\}$ of $H$ in $G \setminus (S^{-1} * K)$ and $L \cup \{1_G\}$ of $K$
   in $G \setminus (S * H)$, the diagonal $H = K$ specialization, and the $D_6$ benchmark of
   Figure 1.
2. **Normal subgroups and parity criteria (Section 3)**: Disjointness $S \cap K H = \emptyset$,
   the admissible cross-connection family $\mathcal{S}$, normal-subgroup coset-symmetry identities
   $S^{-1} K = S H$ and $(S H)^{-1} = S H$, the involutive-coset square criterion and its repairs,
   existence of empty-cross-set subgroup perfect codes when $(|H| \text{ or } [G : H])$ and
   $(|K| \text{ or } [G : K])$ are odd, and emptiness of $S$ for $\{1_G\}_0 \cup H_1$ ($H \ne 1$)
   over abelian groups.
3. **Abelian Sylow $2$-subgroups and cyclic $2$-factor projections (Subsection 3.1)**: Internal
   direct-product decomposition $H \cong (H \cap P) \times (H \cap Q)$ via the Sylow $2$-subgroup
   $P$ and Hall $2'$-subgroup $Q$, unconditional restriction of subgroup perfect codes from $G$ to
   $P$, necessary and sufficient Hall $2'$-conditions for lifting subgroup perfect codes from $P$
   to $G$, nested subgroup rigidity ($H = K$ when $H \le K$, $S \ne \emptyset$, and $S = S^{-1}$),
   and direct-factor projection criteria for $\mathrm{BC}(G; R, L, \emptyset)$ culminating in the
   odd-order/odd-index equivalence over finite cyclic groups.
4. **Dihedral groups (Subsection 3.2)**: Subgroup classification of $D_{2n}$ (`DihedralGroup n`),
   realization of every diagonal pair $H_0 \cup H_1$ in a regular bi-Cayley graph, and two
   infinite non-abelian distinct-subgroup families: $\{1, b\}_0 \cup \{1\}_1$ for all $n \ge 3$ and
   $\{1, b\}_0 \cup \{1, a^{n/2} b\}_1$ for all even $n \ge 3$.

## Section-to-Module Mapping

All paper declarations reside in `namespace Papers.arxiv_2610_16235`.

| Source section (`arXiv:2610.16235v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| General perfect-code & Cayley/bi-Cayley foundations (`[Huang-2018]`) | `PaperLib/Combinatorics/Domination/PerfectCode.lean`, `PaperLib/Combinatorics/SimpleGraph/CayleyPerfectCode.lean` | `SimpleGraph.IsPerfectCode`, `SimpleGraph.leftCayley`, `SimpleGraph.biCayleySum`, `SimpleGraph.exists_isPerfectCode_leftCayley_iff_sylow`, `SimpleGraph.exists_isPerfectCode_leftCayley_iff_of_isCyclic_inf_sylow` |
| Sections 1–2: Introduction, Figure 1, Preliminaries (lines 78–177) | `Papers/arxiv_2610_16235/Preliminaries.lean` | `IsLeftTransversalIn`, `biCayleyCode`, `IsBiCayleyPerfectCode`, `isPerfectCode_biCayley_biCayleyCode_iff`, `isPerfectCode_biCayley_diag_iff`, `isPerfectCode_biCayley_dihedral_three_fig` |
| Section 3: General & Normal Subgroups (lines 178–286) | `Papers/arxiv_2610_16235/NormalSubgroups.lean` | `disjoint_mul_of_isPerfectCode_biCayleyCode`, `admissibleCrossSets`, `NormalSquareProperty`, `exists_isPerfectCode_biCayley_normal_iff`, `isBiCayleyPerfectCode_normal_iff`, `isBiCayleyPerfectCode_of_odd_card_or_index`, `eq_empty_of_isPerfectCode_biCayley_singleton_one_left` |
| Subsection 3.1 (part 1): Sylow $2$-Subgroup Reduction (lines 287–391) | `Papers/arxiv_2610_16235/Sylow.lean` | `infSylowProdInfHallEquiv`, `isLeftTransversalIn_inter_sylow_mul`, `isBiCayleyPerfectCode_subgroupOf_sylow`, `isBiCayleyPerfectCode_iff_sylow_of_card_inf_hall_eq`, `isBiCayleyPerfectCode_abelian_iff_sylow`, `eq_of_le_of_isPerfectCode_biCayley_of_inv_eq_self` |
| Subsection 3.1 (part 2): Cyclic $2$-Factor Projections (lines 393–441) | `Papers/arxiv_2610_16235/Abelian.lean` | `exists_directProduct_zpowers_two_pow`, `eq_bot_or_exists_surjective_directFactorProj_of_isPerfectCode_biCayley_empty`, `exists_isPerfectCode_biCayley_empty_iff_of_isCyclic_inf_sylow`, `exists_isPerfectCode_biCayley_empty_cyclic_iff` |
| Subsection 3.2: Dihedral Groups (lines 442–462) | `Papers/arxiv_2610_16235/Dihedral.lean` | `dihedral_eq_zpowers_r_one_pow_or_eq_closure`, `exists_isPerfectCode_and_isRegularOfDegree_biCayley_dihedral`, `isBiCayleyPerfectCode_dihedral_pair_sr_singleton_one`, `isBiCayleyPerfectCode_dihedral_even_pair_sr` |
| Paper umbrella | `Papers/arxiv_2610_16235.lean` | Re-exports all five paper modules |
