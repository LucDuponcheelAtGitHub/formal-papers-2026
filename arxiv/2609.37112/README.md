# The $\mathrm{v}$-Number of Powers of Ideals Associated with Chessboard Complexes

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Wenjie Huo, Guangjun Zhu, and Jiaxin Li, *"The $\mathrm{v}$-number of powers of ideals associated with chessboard complexes"* (`arXiv:2609.37112v1`).

## Formalization Notes

All numbered theorem and lemma statements in Wenjie Huo, Guangjun Zhu, and Jiaxin Li, *"The $\mathrm{v}$-number of powers of ideals associated with chessboard complexes"* (`arXiv:2609.37112v1`, `vnumberchessboard.tex`) hold as stated. One intermediate step in the proof of Lemma 4.2 requires an adaptive vertex choice rather than arbitrary induced-subcomplex facets; both a counterexample to the intermediate claim and the repaired proof of the lemma are formalized in `Papers/arxiv_2609_37112/FacetIdealSymb.lean` under standard Lean axioms.

### 1. Proof Step in Lemma 4.2 (, `vnumberchessboard.tex:1129–1139`)

- **Source passage**: In the proof of Lemma 4.2 ($\mathrm{v}(\mathcal{F}(\Delta_{m,n})) \ge 2m - 2$ for $n \ge m \ge 2$), given $A \in \mathcal{A}_{\Delta_{m,n}}$ whose facet neighbor set $N_{\Delta_{m,n}}(A) = U \times V$ ($U = [m] \setminus \{i_1, \dots, i_s\}$, $V = [n] \setminus \{j_1, \dots, j_{m-1-s}\}$, $s < m - 1$) has cardinality at least $2$, lines `1129–1139` choose two distinct vertices $x_{a_1, b_1}, x_{a_2, b_2} \in N_{\Delta_{m,n}}(A)$, form the induced subcomplexes $\Delta_{m,n}[W_1]$ and $\Delta_{m,n}[W_2]$ on
  $$W_k = \bigl\{x_{i, j} \;\big|\; i \in U \setminus \{a_k\},\; j \in [n] \setminus V\bigr\} \qquad (k = 1, 2),$$
  take arbitrary facets $F'_{a_1, b_1} \in \mathrm{Facets}(\Delta_{m,n}[W_1])$ and $F'_{a_2, b_2} \in \mathrm{Facets}(\Delta_{m,n}[W_2])$, and assert both that $F'_{a_1, b_1}, F'_{a_2, b_2} \subseteq A_1 = A \cap (U \times ([n] \setminus V))$ and that for every column $\ell \in [n] \setminus V$ the unique rows $r_1 \in U \setminus \{a_1\}$ and $r_2 \in U \setminus \{a_2\}$ matched to $\ell$ by $F'_{a_1, b_1}$ and $F'_{a_2, b_2}$ satisfy $r_1 \ne r_2$.
- **Discrepancy on $\Delta_{3,3}$**: Even when $a_1 \ne a_2$ and $F'_{a_1, b_1}, F'_{a_2, b_2}$ are restricted to lie inside $A_1$, two arbitrary facets of $\Delta_{m,n}[W_1]$ and $\Delta_{m,n}[W_2]$ can match a column $\ell \in [n] \setminus V$ to the same row $r_1 = r_2 \in U \setminus \{a_1, a_2\}$. Explicitly, on $\Delta_{3,3}$ ($m = n = 3$, $0$-indexed on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$), take $U = \{0, 1, 2\}$, $V = \{2\}$ ($s = 0$, $[3] \setminus V = \{0, 1\}$), and
  $$A = \bigl\{(0, 0),\, (0, 1),\, (1, 0),\, (1, 1),\, (2, 0),\, (2, 1)\bigr\} = U \times \{0, 1\}.$$
  Then $A$ is facet-independent in $\Delta_{3,3}$ with minimal vertex cover $N_{\Delta_{3,3}}(A) = U \times V = \{(0, 2), (1, 2), (2, 2)\}$, so $A \in \mathcal{A}_{\Delta_{3,3}}$ and $A_1 = A$. Taking $x_{a_1, b_1} = (0, 2)$ and $x_{a_2, b_2} = (1, 2)$ ($a_1 = 0 \ne 1 = a_2$), so $W_1 = \{1, 2\} \times \{0, 1\}$ and $W_2 = \{0, 2\} \times \{0, 1\}$, the sets $F'_1 = \{(1, 0), (2, 1)\} \subset A$ and $F'_2 = \{(0, 0), (2, 1)\} \subset A$ are facets of $\Delta_{3,3}[W_1]$ and $\Delta_{3,3}[W_2]$ respectively, yet for column $\ell = 1 \in \{0, 1\}$ both facets match $\ell = 1$ to the same row $r_1 = r_2 = 2$ via $(2, 1)$.
- **Formalized counterexample**: `Papers.arxiv_2609_37112.erratum_lowbound2_step_counterexample` (`Papers/arxiv_2609_37112/FacetIdealSymb.lean`).
- **Resolution**: Lemma 4.2 itself holds without any change to its hypotheses or conclusion. Fix $(a_1, b_1) \in U \times V$ and any rook completion $F_{a_1, b_1} \subseteq A \cup \{(a_1, b_1)\}$. For a given column $\ell \in [n] \setminus V$, $F_{a_1, b_1}$ matches $\ell$ to some row $r_1 \in U \setminus \{a_1\}$ with $(r_1, \ell) \in A$. Choosing the second vertex in $U \times V$ adaptively as $(r_1, b_1)$ (deleting row $r_1$ itself rather than an arbitrary $a_2 \ne a_1$), any rook completion $F_{r_1, b_1} \subseteq A \cup \{(r_1, b_1)\}$ must match column $\ell \ne b_1$ to some row $r_2 \in U \setminus \{r_1\}$ with $(r_2, \ell) \in A$, guaranteeing $r_2 \ne r_1$ and $|A \cap (U \times \{\ell\})| \ge 2$ (and dually $|A \cap (\{r\} \times V)| \ge 2$ for each $r \notin U$ by choosing $(a_1, q_1(r)) \in U \times V$). This argument is formalized in `Papers.arxiv_2609_37112.lowbound2_chessboardFacetIdeal` (`Papers/arxiv_2609_37112/FacetIdealSymb.lean`).

## Source & Attribution

- **Title**: *The $\mathrm{v}$-number of powers of ideals associated with chessboard complexes*
- **Author(s)**: Wenjie Huo, Guangjun Zhu, Jiaxin Li
- **Copyright**: Copyright © 2026 Wenjie Huo, Guangjun Zhu, Jiaxin Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37112 (`arXiv:2609.37112v1`); arXiv math.AC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, illustrative example, lemma, and theorem in `arXiv:2609.37112v1` is formalized inside `namespace Papers.arxiv_2609_37112` over an arbitrary field `k` (`[Field k]`) on multivariate polynomial rings `MvPolynomial (Fin m × Fin n) k`. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems, or conditional hypotheses.

## Module Overview

- `Papers/arxiv_2609_37112.lean`: top-level export module re-exporting all six sub-modules.
- `Papers/arxiv_2609_37112/ChessboardComplex.lean`: the chessboard complex `chessboardComplex m n` on `Fin m × Fin n` (`LowerSet (Set (Fin m × Fin n))`), rook graphs `rookGraph q` (`q : Fin m ↪ Fin n`), Stanley–Reisner ideals `chessboardSRIdeal`, facet ideals `chessboardFacetIdeal`, initial degrees of powers, Hall minimal-vertex-cover characterization as Cartesian rectangles `U ×ˢ V` with `U.card + V.card = n + 1`, associated primes, and explicit generator sets for $\Delta_{3,3}$.
- `Papers/arxiv_2609_37112/StanleyReisnerOrd.lean`: exact $\mathrm{v}$-numbers for $I_{\Delta_{m,n}}$ and ordinary powers $I_{\Delta_{m,n}}^t$ across all regimes $1 \le m \le n$ and $t \ge 1$.
- `Papers/arxiv_2609_37112/StanleyReisnerSymb.lean`: combinatorial constants $c_{m,n}$, $d_{m,n}$, $\Gamma_{m,n,t}$ and exact $\mathrm{v}$-numbers for symbolic powers $I_{\Delta_{m,n}}^{(t)}$ (`Ideal.minimalSymbolicPow`).
- `Papers/arxiv_2609_37112/FacetIdealSymb.lean`: exact $\mathrm{v}$-numbers for the facet ideal $\mathcal{F}(\Delta_{m,n})$, boundary $m = 1$ ordinary and symbolic powers, and symbolic powers $\mathcal{F}(\Delta_{m,n})^{(t)}$, including a repaired coupled-completion proof of Lemma 4.2 (`lowbound2_chessboardFacetIdeal`) and the $\Delta_{3,3}$ proof-step counterexample (`erratum_lowbound2_step_counterexample`; see `## Formalization Notes`).
- `Papers/arxiv_2609_37112/FacetIdealOrdSquare.lean`: König regular-matrix characterization of degree-$mt$ monomials in $\mathcal{F}(\Delta_{m,m})^t$ (`monomial_mem_chessboardFacetIdeal_square_pow_iff`), initial-degree lower bound (`lowbound_chessboardFacetIdeal_pow`), and exact square-board formula $\mathrm{v}(\mathcal{F}(\Delta_{m,m})^t) = mt$ for $m \ge 2$ and $t \ge m - 1$.
- `Papers/arxiv_2609_37112/FacetIdealOrd.lean`: exact rectangular ordinary-power formulas for $n \ge 2m - 1$ ($t \ge 2$) and $m < n$ ($t \ge m$), the unified asymptotic formula across all four regimes, and concrete evaluations over $\mathbb{Q}$.

## Source-to-Lean Correspondence

| Source result (`arXiv:2609.37112v1`) | Lean declaration(s) in `Papers.arxiv_2609_37112` |
|:--- |:--- |
| Definition 2.1 | `chessboardComplex`, `chessboardSRIdeal`, `chessboardFacetIdeal` |
| Example 2.2 | `chessboardComplex_three_three_facetIdeal`, `chessboardComplex_three_three_srIdeal` |
| Lemma 2.3, Lemma 2.4, Lemma 2.5 | `MvPolynomial.IsMonomialIdeal.alphaDeg_sub_one_le_vNumber`, `MvPolynomial.IsSquarefreeMonomialIdeal.colon_monomial_eq_of_le_minimalSymbolicPow`, `MvPolynomial.IsSquarefreeMonomialIdeal.colon_minimalSymbolicPow_monomial_eq_iff` (`PaperLib.RingTheory.MvPolynomial.VNumber`) |
| Introduction Theorem 1 & Theorem 3.1 | `vNumber_chessboardSRIdeal` |
| Lemma 3.2 | `lowbound1_chessboardSRIdeal_pow` |
| Theorem 3.3 ($2 \le t \le m/2$), Theorem 3.4 ($t \ge (m+1)/2$), & Introduction Theorem 2 | `vNumber_chessboardSRIdeal_pow_le_half`, `vNumber_chessboardSRIdeal_pow_ge_half`, `vNumber_chessboardSRIdeal_pow` |
| Lemma 3.5 | `lowbound1_chessboardSRIdeal_minimalSymbolicPow` |
| Theorem 3.6 & Introduction Theorem 3 | `vNumber_chessboardSRIdeal_minimalSymbolicPow`, `vNumber_chessboardSRIdeal_minimalSymbolicPow_of_one_le` |
| Lemma 4.1 | `MvPolynomial.vNumber_facetIdeal_eq_sInf_card_assocFacetIndepSets` (`PaperLib.RingTheory.StanleyReisner.FacetIdeal`) |
| Lemma 4.2 | `lowbound2_chessboardFacetIdeal` (with `erratum_lowbound2_step_counterexample`) |
| Theorem 4.3 & Introduction Theorem 4 | `vNumber_chessboardFacetIdeal`, `vNumber_chessboardFacetIdeal_of_one_le` |
| Lemma 4.4 | `lowbound3_chessboardFacetIdeal_minimalSymbolicPow` |
| Theorem 4.5 & Introduction Theorem 5 | `vNumber_chessboardFacetIdeal_minimalSymbolicPow`, `vNumber_chessboardFacetIdeal_minimalSymbolicPow_of_one_le` |
| Lemma 4.6 | `monomial_mem_chessboardFacetIdeal_square_pow_iff` |
| Theorem 4.7 | `vNumber_chessboardFacetIdeal_square_pow` |
| Theorem 4.8 | `vNumber_chessboardFacetIdeal_pow_ge_two_mul` |
| Theorem 4.9 | `vNumber_chessboardFacetIdeal_pow_lt_two_mul` |
| Introduction Theorem 6 | `vNumber_chessboardFacetIdeal_pow` |
