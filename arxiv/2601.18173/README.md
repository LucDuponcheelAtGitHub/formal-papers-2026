# Formalization of `arxiv-2601.18173` — *Vertex degrees in grid graphs associated with 213-avoiding permutations*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This section records the two proof-step discrepancies identified during the formalization of
N. B. Huamaní, *Vertex degrees in grid graphs associated with 213-avoiding permutations*
(`arXiv:2601.18173v1`, `sample-dmtcs-episciences.tex`). All
theorems, propositions, lemmas, corollaries, closed formulas, and asymptotic expansions stated in
Sections 1–9 of `arXiv:2601.18173v1` hold unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

Routine index-existence bounds—specifically the assumption $n \ge 2$ when comparing adjacent
boundary columns $\pi_1, \pi_2$ or $\pi_{n-1}, \pi_n$ in Lemma 2.2(ii) and Lemma 6.1—reflect the
paper's standing $n \ge 2$ setting (line 171) and are made explicit directly in the Lean
hypotheses rather than treated as formalization notes.

---

### 1. Proof of Lemma 6.2: Reversal Symmetry Does Not Preserve $\mathrm{Av}_m(213)$

1. **Source location**: `sample-dmtcs-episciences.tex`
   (`arXiv:2601.18173v1`), Section 6.2, proof of Lemma 6.2, line 514.
2. **Explanation**: After proving $D_m = C_{m-1}$, the proof states that "the proof for $A_m$ is
   analogous by symmetry (reversing left--right)." However, left--right reversal
   $\gamma \mapsto \mathrm{rev}(\gamma)$ maps $\mathrm{Av}_m(213)$ bijectively onto
   $\mathrm{Av}_m(312)$ rather than $\mathrm{Av}_m(213)$, and for $m \ge 3$ the two avoidance
   classes differ (for instance, at $m = 3$, $\gamma = 312 \in \mathrm{Av}_3(213)$ has
   $\mathrm{rev}(\gamma) = 213 \notin \mathrm{Av}_3(213)$). Moreover, reverse-complement
   $\gamma \mapsto \mathrm{rev}(m + 1 - \gamma)$ maps $\mathrm{Av}_m(213)$ bijectively onto
   $\mathrm{Av}_m(132)$ rather than $\mathrm{Av}_m(213)$ (at $m = 3$, $\delta = 132 \in \mathrm{Av}_3(213)$
   has reverse-complement $213 \notin \mathrm{Av}_3(213)$), and no index-reversing dihedral symmetry
   preserves $\mathrm{Av}_m(213)$: the unique nontrivial dihedral symmetry stabilizing
   $\mathrm{Av}_m(213)$ is inversion $\gamma \mapsto \gamma^{-1}$, which does not map initial descents
   to final ascents (for $\gamma = 312 \in \mathrm{Av}_3(213)$, $\gamma_1 > \gamma_2$, whereas
   $\gamma^{-1} = 231 \in \mathrm{Av}_3(213)$ has $(\gamma^{-1})_2 > (\gamma^{-1})_3$). The statement
   $A_m = C_{m-1}$ itself remains true and follows directly from the right-block Catalan
   decomposition.
3. **Compiling Lean counterexample** (`Papers/arxiv_2601_18173/DegreeOne.lean`):
   - `Papers.arxiv_2601_18173.errata_lem_frontback213_reversal_fin3`
4. **Repaired proof** (`Papers/arxiv_2601_18173/DegreeOne.lean`):
   - `Papers.arxiv_2601_18173.finalAscCount_eq` (proves $A_m = C_{m-1}$ for all $m \ge 2$ directly from
     `Equiv.Perm.sum_avoidsFinset_perm213_succ`).

---

### 2. Proof of Lemma 6.4: Omitted $i, j \ge 2$ Boundary Guards in Recurrence and Functional Equation

1. **Source location**: `sample-dmtcs-episciences.tex`
   (`arXiv:2601.18173v1`), Section 6.3, proof of Lemma 6.4, lines 573, 577, 581,
   586, and 590.
2. **Explanation**: In the decomposition $\pi = (\alpha + j + 1)\,1\,(\beta + 1)$ with
   $|\alpha| = i$, $|\beta| = j$, and $i + j = n - 1$, lines 567–568 correctly note that a boundary
   internal peak at the end of $\alpha$ requires $i \ge 2$ (with a final ascent in $\alpha$) and
   that a boundary internal peak at the start of $\beta$ requires $j \ge 2$ (with an initial descent
   in $\beta$). At line 573, however, the boundary contribution is written as
   $\sum_{i+j=n-1} (C_j A_i + C_i D_j) = 2 \sum_{i+j=n-1} C_j C_{i-1} = 2 C_{n-1}$, omitting the
   $i \ge 2$ and $j \ge 2$ conditions (since $A_1 = D_1 = 0$ whereas $C_0 = 1$). Restoring the
   guards removes the $i = 1$ and $j = 1$ terms $2 C_0 C_{n-2} = 2 C_{n-2}$, yielding the true
   boundary contribution $2(C_{n-1} - C_{n-2})$ for $n \ge 2$. Consequently:
   - Line 581's recurrence $P_n = 2 \sum_{i+j=n-1} C_j P_i + 2 C_{n-1}$ fails at $n = 3$
     ($P_3 = 2 \ne 4$).
   - Lines 586–590's generating-function equation $P(x) = 2x C(x) P(x) + 2x(C(x) - 1 - x)$ and
     quotient identity $\frac{2x(C(x) - 1 - x)}{1 - 2x C(x)} = x(x C'(x) - C(x) + 1)$ fail at
     $[x^3]$ ($4 \ne 2$).
   Replacing $2 C_{n-1}$ by $2(C_{n-1} - C_{n-2})$ gives the corrected functional equation
   $(1 - 2x C(x)) P(x) = 2x((1 - x) C(x) - 1)$, whose unique solution in $\mathbb{Q}\llbracket x \rrbracket$
   is $x(x C'(x) - C(x) + 1)$, confirming the lemma's closed formula $Q_1^{\mathrm{int}}(n) = (n - 2) C_{n-1}$
   for all $n \ge 3$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2601_18173/DegreeOne.lean`):
   - `Papers.arxiv_2601_18173.errata_lem_Q1int_recurrence_n3` (counterexample to line 581 at $n = 3$: $2 \ne 4$)
   - `Papers.arxiv_2601_18173.errata_lem_Q1int_ogf_coeff3` (counterexample to lines 586–590 at $[x^3]$: $4 \ne 2$)
4. **Sharp amended theorems** (`Papers/arxiv_2601_18173/DegreeOne.lean`):
   - `Papers.arxiv_2601_18173.totalDeg1Int_repaired_rec`
   - `Papers.arxiv_2601_18173.deg1IntSeries_repaired_functional_eq`
   - `Papers.arxiv_2601_18173.deg1IntSeries_eq`
   - `Papers.arxiv_2601_18173.totalDeg1Int_eq`

## Source & Attribution

- **Title**: *Vertex degrees in grid graphs associated with 213-avoiding permutations*
- **Author(s)**: N. B. Huamaní
- **Source**: [https://arxiv.org/abs/2601.18173](https://arxiv.org/abs/2601.18173) (`arXiv:2601.18173v1`, 2026-01-26, `sample-dmtcs-episciences.tex`)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author under CC0 1.0 Universal (`SOURCE_LICENSE.txt`).
- **Source Paper License**: CC0 1.0 Universal ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The source work is made available under CC0 1.0 without warranties of any kind (Section 4 of CC0 1.0).
- **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization (`Papers/arxiv_2601_18173.lean`, modules under `Papers/arxiv_2601_18173/`, and `README.md`) is an AI-generated formalization adapted from the source preprint; no endorsement by the original author is implied.

---

## Overview & Scope

- **Umbrella Module**: `Papers.arxiv_2601_18173` ([`Papers/arxiv_2601_18173.lean`](Papers/arxiv_2601_18173/))
- **Namespace**: All paper declarations live strictly in `namespace Papers.arxiv_2601_18173`.
- **Coverage**: Complete formalization of all mathematical definitions, lemmas, propositions, theorems, corollaries, and Remark 8.2 in Sections 1–9 of `arXiv:2601.18173v1`, including the full reversal transfer from $\mathrm{Av}_n(213)$ to $\mathrm{Av}_n(312)$. Section 10 summarizes the results informally and notes the open classes $\mathrm{Av}_n(123)$ and $\mathrm{Av}_n(321)$.

## Main Results

Given a permutation $\pi \in S_n$, its grid graph $G_\pi$ is the induced subgraph of the $\mathbb{Z}^2$ lattice graph on $V(G_\pi) = \{(i, j) : 1 \le i \le n,\, 1 \le j \le \pi_i\}$ (formalized directly over `Combinatorics.Grid.polyominoGraph`). For $n \ge 2$, every vertex of $G_\pi$ has degree in $\{1, 2, 3, 4\}$, with $|V(G_\pi)| = \binom{n+1}{2}$, $|E_{\mathrm{vert}}(G_\pi)| = \binom{n}{2}$, and $|E_{\mathrm{hor}}(G_\pi)| = H(\pi) = \sum_{t=1}^{n-1} \min\{\pi_t, \pi_{t+1}\}$.

Summing over $\mathrm{Av}_n(213)$ (and identically over $\mathrm{Av}_n(312)$ via reversal) yields closed forms in terms of central binomial coefficients $B_n = \binom{2n}{n}$ and powers of $4$:

- **Horizontal edges ($n \ge 1$)**: $H_n = \frac{n}{2}\binom{2n}{n} - 4^{n-1}$, with generating function $H(x) = x(1 - 4x)^{-3/2} - x(1 - 4x)^{-1}$.
- **Degree totals ($n \ge 2$)**:
  - $Q_1(n) = (n + 2) C_{n-1} = \dfrac{n + 2}{2(2n - 1)} B_n$,
  - $Q_2(n) = \dfrac{(12n^2 + 44n - 112) B_n + (2n^2 + n - 1) 4^n}{16(n + 1)(2n - 1)}$,
  - $Q_3(n) = \dfrac{(8n^2 - 96n + 88) B_n + (6n^2 + 3n - 3) 4^n}{8(n + 1)(2n - 1)}$,
  - $Q_4(n) = \dfrac{4n^3 - 7n^2 + 29n - 20}{4(n + 1)(2n - 1)} B_n - 7 \cdot 4^{n-2}$.
- **Asymptotic degree proportions ($V_n = \frac{n}{2} B_n$, $n \to \infty$)**:
  - $Q_1(n)/V_n = \frac{1}{2n} + O(n^{-2}) \to 0$,
  - $Q_2(n)/V_n = \frac{\sqrt{\pi}}{8} n^{-1/2} + O(n^{-1}) \to 0$,
  - $Q_3(n)/V_n = \frac{3\sqrt{\pi}}{4} n^{-1/2} + O(n^{-1}) \to 0$,
  - $Q_4(n)/V_n = 1 - \frac{7\sqrt{\pi}}{8} n^{-1/2} + O(n^{-1}) \to 1$.

---

## Module Correspondence

| Source Section / Item | Module | Key Declarations (`Papers.arxiv_2601_18173.*`) |
|:--- |:--- |:--- |
| Sections 1–3 (Definition 2.1, Lemma 2.2, Corollary 2.3, Corollary 2.4, Lemma 2.5, Corollary 2.6, Lemma 3.1) | [`Papers/arxiv_2601_18173/GridGraph.lean`](Papers/arxiv_2601_18173/GridGraph.lean) | `gridVertexFinset`, `gridGraph`, `isPolyomino_gridVertexFinset`, `card_gridVertexFinset`, `card_vertEdgeFinset`, `card_horizEdgeFinset`, `sum_degrees_gridGraph`, `degree_gridGraph_mem_Icc`, `degree_gridVertex_internal`, `degree_gridVertex_zero`, `degree_gridVertex_last`, `card_col_deg4_eq`, `degree_top_internal_eq_one_iff`, `gridGraphReversalIso`, `degCount_mul_revPerm`, `horizEdges_mul_revPerm`, `avoidsPattern213Equiv312`, `decomp213_lt`, `decomp213_splitGlueCast_iff`, `lem_decomp213`, `card_avoids213_eq_catalan` |
| Section 3 upstream Catalan decomposition | `PaperLib.Combinatorics.PermutationPattern.Catalan` | `Equiv.Perm.avoidsFinset`, `Equiv.Perm.splitGlue`, `Equiv.Perm.splitGlueCast`, `Equiv.Perm.avoids213DecompEquiv`, `Equiv.Perm.sum_avoidsFinset_perm213_succ`, `Equiv.Perm.card_avoidsFinset_perm213`, `Equiv.Perm.card_avoidsFinset_perm312` |
| Section 4 (Lemma 4.1, Proposition 4.2, Theorem 4.3) | [`Papers/arxiv_2601_18173/HorizontalEdges.lean`](Papers/arxiv_2601_18173/HorizontalEdges.lean) | `totalHorizEdges`, `horizEdges_splitGlue`, `horizEdges_splitGlueCast`, `totalHorizEdges_succ`, `horizSeries_functional_eq`, `horizSeries_eq`, `horizSeries_eq_inv`, `totalHorizEdges_eq_rat`, `totalHorizEdges_eq`, `sum_avoidsFinset_perm312_horizEdges` |
| Section 5 (Proposition 5.1: $V_n$, $\Sigma_n$, and global linear identities) | [`Papers/arxiv_2601_18173/ClosedForms.lean`](Papers/arxiv_2601_18173/ClosedForms.lean) | `totalVertCount_eq_rat`, `totalVertCount_eq`, `totalDegSum_eq_rat`, `sum_totalDegCount_eq_totalVertCount`, `sum_mul_totalDegCount_eq_totalDegSum` |
| Section 6 (Lemma 6.1, Lemma 6.2, Lemma 6.3, Lemma 6.4, Corollary 6.5; plus $Q_r(n)$ definition from Section 5) | [`Papers/arxiv_2601_18173/DegreeOne.lean`](Papers/arxiv_2601_18173/DegreeOne.lean) | `totalDegCount`, `deg1ColZero_eq`, `deg1ColLast_eq`, `initDescCount_eq`, `finalAscCount_eq`, `totalDeg1Ext_eq`, `deg1IntColCount_splitGlueCast`, `totalDeg1Int_repaired_rec`, `deg1IntSeries_repaired_functional_eq`, `deg1IntSeries_eq`, `totalDeg1Int_eq`, `degCount_one_eq`, `totalDegCount_one_eq`, `totalDegCount_one_eq_rat`, `errata_lem_frontback213_reversal_fin3`, `errata_lem_Q1int_recurrence_n3`, `errata_lem_Q1int_ogf_coeff3` |
| Section 7 (Lemma 7.1, $J_m$, Theorem 7.2) | [`Papers/arxiv_2601_18173/DegreeFour.lean`](Papers/arxiv_2601_18173/DegreeFour.lean) | `deg4TripleCount_shift`, `degCount_four_eq_sum`, `internalOneCount_eq`, `degCount_four_splitGlue`, `degCount_four_splitGlueCast`, `deg4Series_functional_eq`, `deg4Series_closed_mul`, `deg4Series_partial_fractions`, `sum_degCount_four_eq_rat`, `sum_degCount_four_small` |
| Section 8 (Theorem 8.1, Remark 8.2, Corollary 2.6 transfer) | [`Papers/arxiv_2601_18173/ClosedForms.lean`](Papers/arxiv_2601_18173/ClosedForms.lean) | `totalDegCount_two_eq_rat`, `totalDegCount_three_eq_rat`, `totalDegCount_four_eq_rat`, `totalDegCount_all_eq_rat`, `uniformAv213Measure`, `expectation_degCount_uniformAv213`, `expectation_horizEdges_uniformAv213`, `sum_avoidsFinset_perm312_horizEdges_eq`, `sum_avoidsFinset_perm312_all_eq_rat`, `uniformAv312Measure`, `expectation_degCount_uniformAv312`, `expectation_horizEdges_uniformAv312` |
| Section 9 (Corollary 9.1, Corollary 2.6 asymptotics) | [`Papers/arxiv_2601_18173/Asymptotics.lean`](Papers/arxiv_2601_18173/Asymptotics.lean) | `centralBinom_isEquivalent`, `four_pow_div_mul_centralBinom_sub_isBigO`, `totalVertCount_isEquivalent`, `tendsto_totalDegCount_one_div_totalVertCount`..`four`, `totalDegCount_one_div_totalVertCount_isBigO`..`four`, `cor_propsLeading`, `perm312_propsLeading`, `totalDegCount_div_totalVertCount_two`..`four` |

---
