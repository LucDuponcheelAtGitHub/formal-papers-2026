# Formalization of *A note on strong affine semigroups* (`arXiv:2606.28420`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A note on strong affine semigroups*
- **Author(s)**: I. García-Marco, R. Tapia-Ramos, A. Vigneron-Tenorio
- **Copyright**: Copyright © 2026 I. García-Marco, R. Tapia-Ramos, A. Vigneron-Tenorio (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.28420 (`arXiv:2606.28420v1`); arXiv math.AC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This Lean 4 formalization covers the mathematical definitions, propositions, lemmas, theorems, corollaries, algorithm specification, and examples in `Strong_arXiv.tex` (`arXiv:2606.28420`, lines 1–798, and companion figures `RE.pdf`, `tree1.pdf`, `tree2.pdf`) strictly inside `namespace Papers.arxiv_2606_28420`.

Every theorem, lemma, and counterexample in `Papers.arxiv_2606_28420` (as well as the supporting paper-independent modules `PaperLib.RingTheory.MvPolynomial.ToricBetti` and `PaperLib.RingTheory.CohenMacaulay.SemigroupRing`) is proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with `0` `sorry`s and `0` additional axioms (`0` megatheorems). Where compiled source statements or examples required mathematical repairs (five verified items), both the repaired result and a compiling counterexample to the as-printed claim are provided and documented in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents & Source Sections |
| :--- | :--- |
| [`Papers.arxiv_2606_28420.Cones`](Papers/arxiv_2606_28420/Cones.lean) | Coordinate embeddings, `realCone`, `ratCone`, `intCone`, and `leMonoid` (Section 2). |
| [`Papers.arxiv_2606_28420.Preliminaries`](Papers/arxiv_2606_28420/Preliminaries.lean) | `msgSet`, `multSet`, `extraGensSet`, `IsIncomparable`, and `apSet` finiteness (Section 2). |
| [`Papers.arxiv_2606_28420.StrongSemigroup`](Papers/arxiv_2606_28420/StrongSemigroup.lean) | `IsCSemigroup`, `gaps`, `genus`, `bigSemigroup` (`R(E)`), `IsStrong`, `ST E`, monomial orders, and `fbElem` (Section 2). |
| [`Papers.arxiv_2606_28420.Characterizations`](Papers/arxiv_2606_28420/Characterizations.lean) | Non-parallel difference lemma, face inheritance, Lemma 3 (with sharp repair), Corollary 4, and Proposition 5 (Section 3). |
| [`Papers.arxiv_2606_28420.IntroAndErrata`](Papers/arxiv_2606_28420/IntroAndErrata.lean) | Section 1 claims (`msg = Mult` implies strong; `S₁ ⊓ S₂` counterexample for `ESym = {(2,1), (1,2)}`) and Erratum #1 counterexample `⟨5, 6, 9⟩`. |
| [`Papers.arxiv_2606_28420.StrongTree`](Papers/arxiv_2606_28420/StrongTree.lean) | Frobenius adjunction (`strongUnionFrob`), generator removal (`SistMin_S_menos_a`, `SmenosXstrong`), tree `G(E)`, and repaired `computeStrongTree` (`AlgoritmoStrongTree`) (Section 4). |
| [`Papers.arxiv_2606_28420.Example11`](Papers/arxiv_2606_28420/Example11.lean) | Shared 2D cone helpers and Example 9 (`S11`, failure of `(C1)` on `S11 \ {(4,5)}`, finiteness of `ST E11`) (Sections 4–5). |
| [`Papers.arxiv_2606_28420.ExampleAvacio`](Papers/arxiv_2606_28420/ExampleAvacio.lean) | Example 10 (`E12`), finiteness of `ST E12`, and Erratum #5 counterexample (`extraGensSet R(E12) = {(3,2)}`). |
| [`Papers.arxiv_2606_28420.Example16`](Papers/arxiv_2606_28420/Example16.lean) | Semigroup `R(E13)` and Section 5 example applying `rayDeformSemigroup_mem_ST` (`T = R(E13) \ {(9,6), (15,10)}`). |
| [`Papers.arxiv_2606_28420.ExampleTree`](Papers/arxiv_2606_28420/ExampleTree.lean) | Example 11 (exact `35` nodes up to genus `6`, order dependence between `degLex` and `ord1`, and Errata #3/#4 counterexamples). |
| [`Papers.arxiv_2606_28420.Finiteness`](Papers/arxiv_2606_28420/Finiteness.lean) | Numerical family `L(m, g)`, extremal ray deformation (`EconAlgunRayoNoCompleto`), supporting projections and special lines (`AconLineaMinimal` with repaired genus), and finiteness TFAE theorem (Section 5). |
| [`Papers.arxiv_2606_28420.ExampleLineDeform`](Papers/arxiv_2606_28420/ExampleLineDeform.lean) | Section 5 `E17` example (`prop_lineDeformSemigroup`) and Erratum #2 comparison (`gtilde = 2` vs `gtilde = 3` and `a = (3,2)` vs `(5,3)`). |
| [`Papers.arxiv_2606_28420.SpecialStrong`](Papers/arxiv_2606_28420/SpecialStrong.lean) | Special strong affine semigroups, MED equivalence (`prop:MED-NS`), Apéry characterization, `(E + S) ∪ {0}`, and special-strong tree/algorithm (Section 6). |
| [`Papers.arxiv_2606_28420.IndispensableBetti`](Papers/arxiv_2606_28420/IndispensableBetti.lean) | Semigroup ideal `I_S`, Eliahou connectivity (`TheoremShalom`), `TheoremYiYj`, `CorollaryYiYj`, `IndispSimplicial`, and `CM_simplicial_strong` (Section 7). |
| [`Papers.arxiv_2606_28420.Example28`](Papers/arxiv_2606_28420/Example28.lean) | Section 7 example `S28 = ⟨(1,2),(2,0),(4,3),(5,4),(6,5)⟩`: Cohen–Macaulay, simplicial, special strong properties and Betti degrees. |
| [`Papers.arxiv_2606_28420.Example28Ideal`](Papers/arxiv_2606_28420/Example28Ideal.lean) | Verification that the six binomials `Lambda28` form a minimal binomial generating set of `I_{S28}`. |

Supporting `PaperLib` modules added for canonical toric/Betti and Cohen–Macaulay semigroup-ring results (all proved under standard Lean axioms):

- `PaperLib.RingTheory.MvPolynomial.ToricBetti`: connected components of fiber complexes, Betti degrees, Eliahou's connectivity characterization, indispensable monomials, and minimal binomial generating sets of toric ideals.
- `PaperLib.RingTheory.CohenMacaulay.SemigroupRing`: Goto–Suzuki–Watanabe (`1976`) criterion for Cohen–Macaulay simplicial affine semigroup rings (`AddMonoidAlgebra.mem_of_mem_add_of_isCohenMacaulay`).

## Formalization Notes

All items below refer to compiled text and figures in `Strong_arXiv.tex` (`arXiv:2606.28420`, lines 1–798) together with its companion figures `RE.pdf`, `tree1.pdf`, and `tree2.pdf`. Every discrepancy has a compiling counterexample and, where applicable, a proved repaired theorem inside `namespace Papers.arxiv_2606_28420`.

1. **Converse of Lemma 3 (`Strong_arXiv.tex`, Section 3, lines 143–156)**
   - **As stated**: `S` is strong if and only if $\mathrm{Ap}(S, E) = A \sqcup B \sqcup \{0\}$ for some $B \subseteq 2A$.
   - **Counterexample**: Consider the numerical affine semigroup $S = \langle 5, 6, 9 \rangle \subseteq \mathbb{N}$ (`aperyCounterSemigroup` in `IntroAndErrata.lean`). Then $\mathrm{Mult}(S) = \{5\}$, $A = \mathrm{msg}(S) \setminus \{5\} = \{6, 9\}$, and
     $$\mathrm{Ap}(S, \{5\}) = \{0, 6, 9, 12, 18\} = A \sqcup \{12, 18\} \sqcup \{0\}$$
     with $\{12, 18\} \subseteq 2A$, because $5 \notin \{6, 9, 12, 18\}$ while $14, 15, 16, 17, 19, 20, \dots \in S$ and every $n \ge 19$ lies in $5 + S$. However, $S$ is not strong: $6, 12 \in S \setminus \{0\}$ with $6 \ne 12$, yet $6 + 12 - 5 = 13 \notin S$ (the proof at line 153 assumes $a_1 + a_2 \notin \mathrm{Ap}(S, E)$ for distinct $a_1, a_2 \in A$, which holds for $6 + 9 = 15$ but fails for $2a_1 + a_1 = 6 + 12 = 18 = 2 \cdot 9 \in B$).
   - **Lean verification & repair**: Counterexample proved in `erratum1_apery_converse_false` (`IntroAndErrata.lean`); the sharp equivalence adjoining unique $\mathrm{msg}(S)$-expression on $\mathrm{Ap}(S, E)$ is proved in `isStrong_iff_apSet_multSet_and_unique_expr` (`Characterizations.lean`).

2. **Genus formula in Proposition 14 and parameter typos in its Section 5 example (Example 15) (`Strong_arXiv.tex`, lines 380–386, 401–405)**
   - **As stated**: Proposition 14 states that removing the $\tilde{g} + 1$ distinct elements $\{a, a + n, \dots, a + \tilde{g}n\} \subseteq R(E)$ gives $T = R(E) \setminus \{a, a + n, \dots, a + \tilde{g}n\} \in \mathcal{ST}(E)$ with $\mathrm{g}(T) = \tilde{g} + \mathrm{g}(R(E))$. Subsequently, the example at line 404 (Example 15) takes $E = \{(3,1),(3,2),(4,1),(4,2),(5,1),(6,1),(7,1)\}$ (where $\mathrm{g}(R(E)) = 1$ with single gap $(2,1)$ and $A = \{(5,2), (5,3)\}$) and writes $a = (3,2)$ and removes four elements $a, a+(3,2), a+2(3,2), a+3(3,2)$ while stating $\mathrm{g}(T) = 4$ and $\mathrm{msg}(T) \setminus \mathrm{Mult}(T) = \{(5,2), (14,9)\}$.
   - **Discrepancy**:
     - Removing $\tilde{g} + 1$ elements from $R(E)$ increases the genus by $\tilde{g} + 1$, so the sharp formula is $\mathrm{g}(T) = \tilde{g} + 1 + \mathrm{g}(R(E))$.
     - At line 404, $(3,2) \in E$ rather than $A$; the intended generator is $a = (5,3) \in A$. Furthermore, removing four elements ($\tilde{g} = 3$, giving $a + 3n = (14,9)$) yields $\mathrm{g}(T_3) = 5$ and $\mathrm{msg}(T_3) \setminus E = \{(5,2), (17,11)\}$, whereas $\mathrm{g}(T_2) = 4$ and $\mathrm{msg}(T_2) \setminus E = \{(5,2), (14,9)\}$ arise from removing three elements ($\tilde{g} = 2$, i.e., $\{(5,3), (8,5), (11,7)\}$).
   - **Lean verification & repair**: Repaired genus $\mathrm{g}(T) = \tilde{g} + 1 + \mathrm{g}(R(E))$ proved in `prop_lineDeformSemigroup` (`Finiteness.lean`); both parameterizations $T_2, T_3 \in \mathcal{ST}(E_{17})$ and $(3,2) \in E_{17} \setminus \mathrm{extraGens}(R(E_{17}))$ verified in `erratum2_prop385_and_example404` (`ExampleLineDeform.lean`).

3. **Loop guard in Algorithm 1 (`Strong_arXiv.tex`, Section 4, lines 270–297, especially line 282)**
   - **As stated**: Line 280 initializes $i \leftarrow \mathrm{g}(B)$ (meaning $\mathrm{g}(R(E))$), and line 282 iterates `\While{B \neq \emptyset \text{ and } i \le g}` (plus line 288 writes $\mathrm{Fb}_E(S) \prec x$ rather than $\mathrm{Fb}_E(T) \prec a$).
   - **Discrepancy**: When $i = g$, the body of the loop constructs one-element removals of genus $i + 1 = g + 1 > g$ and inserts them into $X$. For instance, for Example 11 ($E_{13}$) at $g = 6$, the `i = 6` pass produces level-4 semigroups of genus $7$ such as $R(E_{13}) \setminus \{(5,2), (5,3), (9,6), (13,2)\}$. The correct loop guard is $i < g$.
   - **Lean verification & repair**: Repaired algorithm `computeStrongTree` with `mem_computeStrongTree_iff` (`StrongTree.lean`), and explicit genus-7 strong semigroup witness `erratum3_level4_genus7_mem_ST` (`ExampleTree.lean`).

4. **Leaf label and figure truncation in Example 11 (`Strong_arXiv.tex`, Section 4, lines 311–332, `tree1.pdf`, `tree2.pdf`)**
   - **As stated**: Line 311 states that Algorithm 1 produces 35 strong semigroups of genus at most $6$, and line 317 describes the rightmost leaf of Figure 2 as having label $(20,3)$ and representing $R(E) \setminus \{(3,2), (20,3)\}$.
   - **Discrepancy**: As established in `RE.pdf` and line 302, $(3,2)$ is a gap of $R(E_{13})$, not a minimal generator; moreover $(7,1), (13,2) \in R(E_{13}) \setminus \{(20,3)\}$ while $(7,1) + (13,2) = (20,3)$, so $R(E_{13}) \setminus \{(20,3)\}$ is not additively closed. The depth-1 ancestor is $(13,2)$ (mislabeled $(3,2)$ in `Strong_arXiv.tex:317` and `tree1.pdf`, whereas `tree2.pdf` correctly labels `(13, 2)`), giving the genus-5 semigroup $R(E_{13}) \setminus \{(13,2), (20,3)\}$. Additionally, `tree1.pdf` and `tree2.pdf` depict only levels 0–2 ($1 + 4 + 10 = 15$ nodes), omitting all $20$ genus-6 nodes of level 3 that make up the $35$ semigroups at line 311.
   - **Lean verification**: Verified in `exampleTree_computeStrongTree_card` and `erratum4_tree_labels_and_counts` (`ExampleTree.lean`).

5. **Non-empty $A = \mathrm{msg}(R(E)) \setminus E$ in Example 10 (`Strong_arXiv.tex`, Section 4, lines 262–264)**
   - **As stated**: For $E = \{(1,1), (1,2), (3,1), (4,1)\}$, the example claims that $R(E)$ is minimally generated by $E$, hence $A = \emptyset$ and no strong $\mathcal{C}$-semigroup is strictly contained in $R(E)$.
   - **Counterexample**: The cone $\mathcal{C}(E)$ consists of $(x, y) \in \mathbb{N}^2$ with $y \le 2x$ and $x \le 4y$, and $R(E) = (\mathcal{C}(E) \setminus \{(2,1)\})$ has $A = \mathrm{msg}(R(E)) \setminus E = \{(3,2)\} \ne \emptyset$ (every nonzero decomposition $(3,2) = a + b$ in $R(E)$ uses $(2,1)$ or leaves a vector outside $\mathcal{C}(E)$). Consequently, $\langle E \rangle = R(E) \setminus \{(3,2)\}$ is a strong $\mathcal{C}$-semigroup with $\mathrm{Mult}(\langle E \rangle) = E$ strictly contained in $R(E)$ (still satisfying line 344 that $\mathcal{ST}(E)$ is finite).
   - **Lean verification**: Counterexample and finiteness of $\mathcal{ST}(E_{12})$ verified in `erratum_exampleAvacio_counterexample` and `example12_finite_strong_semigroups` (`ExampleAvacio.lean`).
