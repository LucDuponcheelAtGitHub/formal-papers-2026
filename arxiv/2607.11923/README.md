# Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Prarthana Agrawal, Abdurrahman Hadi Erturk, and Ard A. Louis,
*Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle* (`arXiv:2607.11923v1`),
carried out unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source & Attribution

- **Title**: *Counting Connected and Disconnected Ways to Assemble a Jigsaw Puzzle*
- **Author(s)**: Prarthana Agrawal, Abdurrahman Hadi Erturk, Ard A. Louis
- **Copyright**: Copyright © 2026 Prarthana Agrawal, Abdurrahman Hadi Erturk, Ard A. Louis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.11923 (`arXiv:2607.11923v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, theorems, formulas, structural comparisons, and exact
$3 \times 2$ puzzle enumerations in `puzzle_paper_arxiv.tex`
(`arXiv:2607.11923v1`) under standard Lean axioms:

1. **Graph-theoretic formulation (Sections 3–4)**: Representation of an $n$-piece jigsaw puzzle as
   a finite simple graph $G = (V, E)$, linear vertex orderings $\pi : \mathrm{Fin}\,|V| \simeq V$,
   single-seed connected assembly sequences (`IsSuccessiveOrdering`, $\sigma(G)$), bad vertices
   (`IsBadVertex`, `badVertices`), multi-component assembly sequences (`multiComponentCount`,
   $A_k(G)$), multi-seed connected assembly sequences (`IsMultiSeedConnected`, $\tau(G, S)$), the
   closed-neighborhood coefficients $a(I) = |V \setminus N_G[I]|$ and $b(I)$, and the successive
   ordering polynomial $P_G(x)$.
2. **Exact counting formulas (Sections 4.1–4.2)**:
   - Equivalence between single-seed connected assembly and absence of bad vertices
     (`isSuccessiveOrdering_iff_no_badVertex`), $A_0(G) = \sigma(G)$
     (`multiComponentCount_zero_eq_sigma`), independence of bad vertex sets
     (`isIndepSet_badVertices`), and partition of all $|V|!$ orderings
     (`sum_multiComponentCount_eq_factorial`).
   - Exact count $|B_I| = (|V| - 1)!\,a(I)\,b(I)$ for independent sets $I$
     (`card_badSetOrderings_eq`) and the inclusion-exclusion formula
     $\sigma(G) = |V|! \sum_{I \subseteq V \text{ indep.}} (-1)^{|I|} \frac{a(I)}{|V|} b(I)$
     (`sigma_eq_sum_indepSet`).
   - Exact multi-seed connected assembly formula
     $\tau(G, S) = |S|!(|V| - |S|)! \sum_{I \subseteq V \setminus N_G[S] \text{ indep.}} (-1)^{|I|} b_{G - S}(I)$
     (`tau_eq_sum_indepSet`).
3. **Successive ordering polynomial & strategy comparison (Sections 4.3 & 5)**:
   - Polynomial expansion $|V|!\,P_G(x) = \sum_{r=0}^{|V|-1} A_r(G)(1 + x)^r$
     (`factorial_mul_successiveOrderingPoly_eq`) and derivative extraction
     $A_k(G) = \frac{|V|!}{k!} P_G^{(k)}(-1)$ (`multiComponentCount_eq_derivative_eval`).
   - Independence-number bound $A_k(G) = 0$ for $k \ge \alpha(G)$
     (`multiComponentCount_eq_zero_of_indepNum_le`), together with $\alpha(G_{5\times 5}) = 13$
     (`indepNum_rectGridGraph_five`) and $\alpha(G_{3\times 3}) = 5$
     (`indepNum_rectGridGraph_three`).
   - Strategy comparison inequality $\sum_{|S| = k + 1,\, S \text{ indep.}} \tau(G, S) \le A_k(G)$
     (`sum_tau_le_multiComponentCount`) and its exact equality characterization
     (`sum_tau_eq_multiComponentCount_iff`).
4. **Complete $3 \times 2$ jigsaw puzzle analysis (Sections 2, 4.1.1, 4.2.1, 4.3.1, and Supplementary Material A.1–A.3)**:
   - Exact verification on `Combinatorics.Grid.rectGridGraph 3 2` of all concrete example
     sequences, Table 1 independent-set symmetry classes and $(a(I), b(I))$ values, the
     polynomial $P_G(x) = 1 + \frac{5}{6}x + \frac{11}{90}x^2$, the three-seed counts
     $\tau(G, \{a,c,e\}) = \tau(G, \{b,d,f\}) = 36$ ($72$ total), and every symmetry-class
     breakdown in Supplementary Material Tables A1–A4 ($208 + 424 + 88 = 720$).

Numerical tables for larger $N \times N$ grids ($3 \times 3$ through $6 \times 6$) and the $5 \times 5$
polynomial coefficients reported in Section 5 from external enumeration scripts are computational
table outputs rather than general theorems, while the structural identities and independence bounds
governing them are proved unconditionally above.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers.arxiv_2607_11923` | Top-level re-export of all paper modules |
| `Papers.arxiv_2607_11923.Defs` | Core definitions (`VertexOrdering`, `IsSuccessiveOrdering`, `sigma`, `IsBadVertex`, `badVertices`, `multiComponentCount`, `IsMultiSeedConnected`, `tau`, `aCoeff`, `bCoeff`, `successiveOrderingPoly`) and structural equivalences |
| `Papers.arxiv_2607_11923.OrderingsFormula` | Exact bad-set event count, inclusion-exclusion formula for $\sigma(G)$, and reduced-graph formula for $\tau(G, S)$ |
| `Papers.arxiv_2607_11923.PolynomialAndComparison` | Polynomial expansion, $k$-th derivative extraction for $A_k(G)$, strategy comparison inequality/equality characterization, and rectangular grid independence bounds |
| `Papers.arxiv_2607_11923.Puzzle3x2` | Complete $3 \times 2$ puzzle enumerations, Table 1 values, polynomial evaluation, and Supplementary Material Sections A.1–A.3 |
