# Formalization of *PBNF-transform as a formulation of Propositional Calculus, II* (`arXiv:2602.11848v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *PBNF-transform as a formulation of Propositional Calculus, II*
- **Author(s)**: Pelle Brooke Borgeke (Linnaeus University)
- **Source**: https://arxiv.org/abs/2602.11848 (`arXiv:2602.11848v1`, February 2026)
- **Copyright**: Copyright © 2026 Pelle Brooke Borgeke, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original preprint is licensed without warranties of any kind
  (see Section 5 of the CC BY 4.0 legal code,
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2602_11848/*.lean`)
  and companion documentation (`README.md`) are an AI-generated
  formalization adapted from `arXiv:2602.11848v1`; mathematical definitions, theorems, and proofs
  have been translated and formalized in Lean 4, with statement and table discrepancies documented
  under `## Formalization Notes` below. No endorsement by or affiliation with the original author or
  copyright holder is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and algebraic example in Sections 1–4 of
`arXiv:2602.11848v1` is formalized and proved inside `namespace Papers.arxiv_2602_11848` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with minor typographical
discrepancies in individual table entries, displays, and remarks formalized via both explicit
counterexample theorems and sharp repaired statements (see `## Formalization Notes` below) — with no
imported megatheorems, no conditional open-conjecture hypotheses, and no unformalized sections:

1. **Binary PBNF Transform Families and Truth-Matrix Duality (Sections 1–2)**:
   All 16 binary Boolean operators `(Fin 2 → ZMod 2) → ZMod 2`, the Boolean polynomial ring
   $\mathcal{B}_2$ (`CommRingCat.Booleanization (MvPolynomial (Fin 2) (ZMod 2))`), 4-entry truth
   vectors, $2 \times 2$ truth matrices (`Matrix (Fin 2) (Fin 2) (ZMod 2)`), and the four canonical
   Polynomial Boolean Normal Form (PBNF) transform bijections $\mathcal{H}^*$, $\mathcal{H}'$,
   $\mathcal{H}''$, and $\mathcal{H}^{**}$ onto multilinear polynomials in
   `MvPolynomial (Fin 2) (ZMod 2)`, together with unique quadratic normal forms
   $a_1 pq + a_2 p + a_3 q + a_4$, Boolean algebra laws (Lemma 2.1), connective elimination
   (Example 2.2), complement-space polynomials (Theorem 2.3), De Morgan duality (Example 2.4),
   and pullback / Church duality (Theorem 2.5 and the four-family summary table).
2. **Primitive Connectives and Polynomial Operator Generators (Section 3)**:
   Classification of `(3-1)` and `(1-3)` binary operators via non-affinity and quadratic PBNF
   coefficients, unit-square minterm and subset-sum polynomial bases, functional completeness of
   `{f, ¬}` iff `f` is a `(3-1)` or `(1-3)` operator (Theorem 3.1), uniqueness of the Sheffer
   stroke `↑` and Peirce arrow `↓` as single binary generators (Theorem 3.2), the diagonal locus
   `p ↑ q = p ↓ q ↔ p = q` (Example 3.3), cardinality and Venn-region separation between unary and
   binary operator spaces alongside PBNF polynomial identification of `p ↑ p` with embedded `¬p`
   (Remark 3.4, Theorem 3.5, Proposition 3.6), and completeness of Church's self-dual basis `{⇒, ⇍}`
   contrasted with affine closure of `{⇔, ⇎}` (Proposition 3.7, Remark 3.8).
3. **Singular Operators, Klein Four-Group Actions, and Demi-Negation Cycles (Section 4)**:
   The four singular Boolean operators `{=, -, ¬, +}` on `(Fin 1 → ZMod 2) → ZMod 2`, unique linear
   PBNF normal forms in $\mathcal{B}_1$, the four pairwise distinct dual unary PBNF spaces
   (Theorem 4.1), the matrix-transpose additive isomorphism between `p`- and `q`-selector subgroups
   (Eq. (4.3)), involutive Klein four-group translation actions and `{|, ⇔}` extensions
   (Definition 4.2, Proposition 4.3, Remark 4.4), coordinate lowering/lifting, $2 \times 2$ row
   stacking, non-distributivity `(p_x + p_y) ≠ (x ∘ y)(p)`, and creation–annihilation identities
   (Theorems 4.5 and 4.6), impossibility of unary square roots of negation in the normal space
   contrasted with complement-space, four-valued Belnap–Dunn $\mathbb{Z}_4$, and six-step
   negacyclic triad decompositions (Theorem 4.7, Remark 4.8, Proposition 4.9), and lowering
   De Morgan laws together with the complete $4 \times 16$ singular-on-binary operator table
   (Lemma 4.10, Definition 4.11, Theorem 4.12, Remark 4.13).

Reusable general foundations on Boolean superposition clones, Post's five precomplete classes,
Post's Functional Completeness Theorem, Klein four-group Boolean duality actions, and negacyclic
shift roots of complementation live in `PaperLib/Logic/Propositional/` (`Clone.lean` and
`Duality.lean`).

## Module Layout

| Paper Section (`arXiv:2602.11848v1`) | Lean Module | Key Declarations (`Papers.arxiv_2602_11848.*`) |
| :--- | :--- | :--- |
| §§1–4: Shared definitions & evaluation lemmas | `Papers/arxiv_2602_11848/Defs.lean` | `pbnfNormal`, `pbnfCompl`, `pbnfPullback`, `pbnfPullbackCompl`, `singularActUnary`, `singularActP`, `singularActQ` |
| §§1–2: Binary PBNF families, truth matrices, Lemma 2.1, Example 2.2 | `Papers/arxiv_2602_11848/Families.lean` | `existsUnique_quadratic_pbnfNormal`, `binaryTruthVecEquiv`, `binaryTruthMatrixEquiv`, `pbnfNormal_boolOrOp` |
| §2: Complement, pullback & Church-dual families (Theorems 2.3 & 2.5, Example 2.4) | `Papers/arxiv_2602_11848/DualFamilies.lean` | `pbnfCompl_boolAndOp`, `pbnfPullback_boolImpOp`, `pbnfPullbackCompl_boolOrOp`, `boolChurchDual_boolOrOp` |
| §3: Binary generators with negation & unit-square basis (Theorem 3.1) | `Papers/arxiv_2602_11848/Generators.lean` | `IsThreeOneOp`, `IsOneThreeOp`, `isFunctionallyComplete_binaryUnary_not_iff_threeOne_or_oneThree` |
| §3: Sheffer/Peirce uniqueness, diagonal negation & self-dual pairs (Theorems 3.2 & 3.5, Propositions 3.6 & 3.7) | `Papers/arxiv_2602_11848/ShefferAndSelfDual.lean` | `forall_binary_cloneGen_singleton_iff`, `boolNandOp_eq_boolNorOp_iff`, `pbnfNormal_nand_diag_eq_embedUnary_boolNotOp`, `forall_binary_cloneGen_imp_convNimp` |
| §4: Singular operators, Klein 4-group action & creation/annihilation (Theorems 4.1, 4.5 & 4.6, Proposition 4.3) | `Papers/arxiv_2602_11848/SingularOperators.lean` | `unaryPbnfNormal`, `selectorGroupPAddEquivQ`, `singular_value_add_ne_comp_act`, `annihil_add_add_create` |
| §4: Demi-negation, triad cycle & $4 \times 16$ singular actions (Theorems 4.7 & 4.12, Proposition 4.9, Lemma 4.10) | `Papers/arxiv_2602_11848/DemiNegationAndActions.lean` | `not_exists_unaryBoolOp_sq_boolNotOp`, `demiNegFour`, `pbnfTriadEval_iterate_two`, `pbnfTriadEval_iterate_three`, `singularActP_annihil_boolOrOp` |

## Formalization Notes

Several individual table cells, displayed expressions, and modular-4 notes in
`arXiv:2602.11848v1` (`document.tex`) contain minor typographical
discrepancies relative to the paper's own definitions and surrounding tables. In each case, the
formalization proves both an explicit counterexample theorem under standard Lean axioms and the
corresponding sharp repaired theorem (together with all downstream results):

1. **Example 2.2, Row `(1')` (`document.tex`, line 105, `arXiv:2602.11848v1`)**:
   - **Source text**: Row `(1')` writes $\neg(p \uparrow q) = (p \uparrow q)(p \uparrow q)$ as an
     alternative expression for $p \wedge q$.
   - **Formalization**: In Boolean algebra over $\mathbb{Z}_2$, the pointwise product
     $(p \uparrow q)(p \uparrow q) = p \uparrow q$ differs from $p \wedge q$ at $(0, 0)$
     (`Papers.arxiv_2602_11848.boolNandOp_mul_self_ne_boolAndOp`,
     `Papers.arxiv_2602_11848.boolPoly_nand_sq_ne_and` in `Papers/arxiv_2602_11848/Families.lean`),
     whereas both $\neg(p \uparrow q)$ and the Sheffer self-composition $(p \uparrow q) \uparrow (p \uparrow q)$
     equal $p \wedge q$ (`Papers.arxiv_2602_11848.boolAndOp_eq_not_nand` and
     `Papers.arxiv_2602_11848.boolAndOp_eq_nand_self`).

2. **Theorem 2.3, Row `(6)` (`document.tex`, line 119, `arXiv:2602.11848v1`)**:
   - **Source text**: In the complement family $\mathcal{H}' = g(p, q, 0)$ (defined by adding $1$ to
     the normal PBNF polynomial in $\mathcal{H}^* = g(p, q, 1)$), row `(6)` lists $(p \mid q) \mapsto pq$.
   - **Formalization**: Throughout `arXiv:2602.11848v1` (`document.tex`, lines 52, 82, and 194), the
     symbol $\mid$ denotes exclusive-or (`XOR`), whose normal polynomial is $p + q$ and whose
     complement-family polynomial is $p + q + 1$ (matching line 194 of the summary table), whereas
     $pq$ is the complement-family polynomial of the Sheffer stroke $p \uparrow q$ (line 190).
     Evaluating at $(0, 0) \in \mathbb{Z}_2^2$ refutes $(p \mid q) \mapsto pq$
     (`Papers.arxiv_2602_11848.eval_zero_pbnfCompl_boolXorOp_ne`,
     `Papers.arxiv_2602_11848.pbnfCompl_boolXorOp_ne_polyP_mul_polyQ` in
     `Papers/arxiv_2602_11848/DualFamilies.lean`), and the sharp identities for both connectives are
     proved in `Papers.arxiv_2602_11848.pbnfCompl_boolXorOp` ($p + q + 1$) and
     `Papers.arxiv_2602_11848.pbnfCompl_boolNandOp` ($pq$).

3. **Theorem 2.5 and Four-Family Summary Table (`document.tex`, lines 126–127, 133, 198, `arXiv:2602.11848v1`)**:
   - **Source text**:
     1. In Theorem 2.5, rows $p$ and $q$ (lines 126–127) print $p + 1$ and $q + 1$ in column
        $\mathcal{H}^{**} g(p', q', 0)$, and row $\neg p \Rightarrow \neg q$ (line 133) prints
        $(p + 1)q + 1$ in column $\mathcal{H}'' g(p', q', 1)$.
     2. In the four-family summary table (line 198), row $\iota_0$ (the constant contradiction $0$)
        prints $p(p + 1)(q + 1) + 1$ in column $\mathcal{H}''$ and $p(p + 1)(q + 1)$ in column
        $\mathcal{H}^{**}$ (repeating the entries of $\iota_1$ from line 196).
   - **Formalization** (`Papers/arxiv_2602_11848/DualFamilies.lean`):
     - Under $g^{**}(\mathrm{op})(p, q) = g^*(\mathrm{op})(p + 1, q + 1) + 1$, the selectors satisfy
       $g^{**}(p) = p$ and $g^{**}(q) = q$ (matching lines 160 and 164 of the summary table),
       refuted at $(1, 1)$ by `Papers.arxiv_2602_11848.eval_one_pbnfPullbackCompl_projPOp_ne`,
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_projPOp_ne_polyP_add_one`,
       `Papers.arxiv_2602_11848.eval_one_pbnfPullbackCompl_projQOp_ne`, and
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_projQOp_ne_polyQ_add_one`, and proved in
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_projPOp` and
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_projQOp`.
     - Under $g''(\mathrm{op})(p, q) = g^*(\mathrm{op})(p + 1, q + 1)$, substituting
       $p \mapsto p + 1$ and $q \mapsto q + 1$ into $(p + 1)q + 1$ gives $p(q + 1) + 1$ (matching
       line 179 of the summary table), refuted at $(1, 0)$ by
       `Papers.arxiv_2602_11848.eval_one_zero_pbnfPullback_contrapositive_boolImpOp_ne` and
       `Papers.arxiv_2602_11848.pbnfPullback_contrapositive_boolImpOp_ne`, and proved in
       `Papers.arxiv_2602_11848.pbnfPullback_contrapositive_boolImpOp`.
     - In $\mathcal{B}_2$, $p(p + 1)(q + 1) = 0$ because $p(p + 1) = 0$, so $g''(\iota_0) = 0$ and
       $g^{**}(\iota_0) = 1$, refuted at $(0, 0)$ by
       `Papers.arxiv_2602_11848.eval_zero_pbnfPullback_contraOp_ne`,
       `Papers.arxiv_2602_11848.pbnfPullback_contraOp_ne_one`,
       `Papers.arxiv_2602_11848.eval_zero_pbnfPullbackCompl_contraOp_ne`, and
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_contraOp_ne_zero`, and proved in
       `Papers.arxiv_2602_11848.pbnfPullback_contraOp`,
       `Papers.arxiv_2602_11848.pbnfPullbackCompl_contraOp`,
       `Papers.arxiv_2602_11848.boolPoly_contraOp_normal_eq_zero`, and
       `Papers.arxiv_2602_11848.boolPoly_contraOp_pullback_eq_zero`.

4. **Remark 3.4, Theorem 3.5, and Eq. (3.2) (`document.tex`, line 211, `arXiv:2602.11848v1`)**:
   - **Source text**: Theorem 3.5 states informally that $(p \uparrow p) = \neg p$ is
     *"undecidable"* in operator space or Boolean normal forms, while its proof describes the
     arity/Venn-region mismatch between 4-entry binary $p'(0011)$ (areas 3 and 4) and 2-entry
     unary $\neg p(01)$ (area 2) resolved by polynomial equality in PBNF. Preceding it, Remark 3.4
     prints the symbol set $y = (0, p, p+1, 0)$ (repeating $0$ instead of $1$), and Eq. (3.2)
     writes $0 \mid 0 = 0 \downarrow 0 = 1$ using $\mid$ for the Sheffer stroke $\uparrow$.
   - **Formalization** (`Papers/arxiv_2602_11848/ShefferAndSelfDual.lean`):
     - The operator-space and CBNF/Venn-region mismatch is formalized via cardinality and arity
       separation (`Papers.arxiv_2602_11848.not_nonempty_equiv_unary_binary_ops`,
       `Papers.arxiv_2602_11848.card_venn_regions_unary_ne_binary`,
       `Papers.arxiv_2602_11848.cbnf_true_regions_boolNotOp_vs_nand`, and
       `Papers.arxiv_2602_11848.leibniz_weight_separation_boolNotOp_nandDiag`), while the
       polynomial-space equality is proved via the injective embedding
       `Papers.arxiv_2602_11848.embedUnaryPolyToBinary` in
       `Papers.arxiv_2602_11848.pbnfNormal_nand_diag_eq_embedUnary_boolNotOp` and
       `Papers.arxiv_2602_11848.quine_ext_set_nand_diag_eq_boolNotOp`.
     - The Remark 3.4 symbol-set typo `y = (0, p, p+1, 0)` is refuted by
       `Papers.arxiv_2602_11848.remark_3_4_symbol_set_typo_ne` alongside
       `Papers.arxiv_2602_11848.range_embedUnary_anfPoly` (`{0, polyP, polyP + 1, 1}`), and
       `0 ↑ 0 = 1` vs. `0 ⇎ 0 = 0 ≠ 1` is recorded in `Papers.arxiv_2602_11848.boolNandOp_zero_zero`
       and `Papers.arxiv_2602_11848.boolXorOp_zero_zero_ne_one`.

5. **Section 4 Pullback-Complement Unary Display (`document.tex`, line 216, `arXiv:2602.11848v1`)**:
   - **Source text**: The inline display $op_{x_1, x_2}^{**} = \{=(0,1), -(1,1), +(0,0), \neg(1,0)\}$
     repeats $op_{x_1, x_2}^*$.
   - **Formalization** (`Papers/arxiv_2602_11848/SingularOperators.lean`): Combining input reversal
     $(1, 0) \mapsto (0, 1)$ with output complementation $0 \leftrightarrow 1$ as in Theorem 4.1(4)
     (line 217) sends $=$ to $(1, 0)$ and $\neg$ to $(0, 1)$
     (`Papers.arxiv_2602_11848.unaryTruthPair_boolChurchDual_ne`,
     `Papers.arxiv_2602_11848.unaryTruthPair_boolChurchDual_ops`, and
     `Papers.arxiv_2602_11848.nodup_unaryPbnfFamilies`).

6. **Theorem 4.6 Proof Display (`document.tex`, line 250, `arXiv:2602.11848v1`)**:
   - **Source text**: The theorem statement $\langle p_-, p_+ \rangle \circ \langle p_+, p_- \rangle = 0$
     holds over $\mathbb{Z}_2^2$, whereas the final line of the proof writes
     $(1, 1) + (1, 1) + 1 = (1, 1) = p_+$ with an extraneous $+ 1$.
   - **Formalization** (`Papers/arxiv_2602_11848/SingularOperators.lean`): Proved in
     `Papers.arxiv_2602_11848.annihil_add_create_self_cancel` and
     `Papers.arxiv_2602_11848.truthPair_annihil_create_self_cancel`, with the proof-line typo
     refuted in `Papers.arxiv_2602_11848.annihil_add_create_self_cancel_add_one_ne_zero` and
     `Papers.arxiv_2602_11848.truthPair_annihil_create_self_cancel_add_one_ne_zero`.

7. **Remark 4.8 Modular-4 Arithmetic (`document.tex`, lines 285–286, `arXiv:2602.11848v1`)**:
   - **Source text**: In the modular-$4$ cyclic table for four-valued demi-negation, the prose
     remark states that both $2$ and $3$ square to $2$ (with $2$ its own inverse) and writes
     $-(\neg) p = -\neg(1, 0) = -(0, 1) = (1, 1) = +p$ and
     $+\neg(p) = +\neg(1, 0) = +(0, 1) = (1, 1) = +p$.
   - **Formalization** (`Papers/arxiv_2602_11848/DemiNegationAndActions.lean`): In $\mathbb{Z}_4$,
     generators $1$ and $3$ satisfy $1 + 1 = 2$ and $3 + 3 \equiv 2 \pmod{4}$ (so $1$ and $3$
     square to negation $2$, whereas $2 + 2 \equiv 0 \pmod{4}$ makes $2$ an involution rather than
     a square root of negation); moreover `-(¬p)` (`1 + 2 = 3`) indeed equals `+p` (`(1, 1)`),
     whereas `+(¬p)` (`3 + 2 ≡ 1` mod 4) yields `-p` (`(0, 0)`) rather than `+p` (`(1, 1)`).
     Refuted in `Papers.arxiv_2602_11848.two_add_two_ne_two_zmod4`,
     `Papers.arxiv_2602_11848.iterate_two_sq_demiNegFour_ne_neg`, and
     `Papers.arxiv_2602_11848.demiNegFour_create_not_eq_annihil`, with the sharp cyclic theorems
     proved in `Papers.arxiv_2602_11848.demiNegFour_annihil_not_eq_create`,
     `Papers.arxiv_2602_11848.iterate_two_demiNegFour`,
     `Papers.arxiv_2602_11848.iterate_two_iterate_three_demiNegFour`, and
     `Papers.arxiv_2602_11848.iterate_zmod4_add_demiNegFour`.

8. **Proposition 4.9 Triad Step Count (`document.tex`, line 290, `arXiv:2602.11848v1`)**:
   - **Source text**: The proposition writes $g'(g'(g(p, q, 1))) = g(p', q', 1)$ and
     $g'((g'(g'(g(p, q, 1)))) = g(p', q', 1')$ (with three $g'$ applications and an extraneous
     opening parenthesis).
   - **Formalization** (`Papers/arxiv_2602_11848/DemiNegationAndActions.lean`): In the
     accompanying six-step negacyclic diagram (`document.tex`, lines 291–294), $g(p', q', 1)$ is
     reached at step $2$ (`Papers.arxiv_2602_11848.pbnfTriadEval_iterate_two`) and $g(p', q', 1')$
     is reached at step $3$ (`Papers.arxiv_2602_11848.pbnfTriadEval_iterate_three`), whereas step
     $4$ yields $g(p, q', 1')$ (`Papers.arxiv_2602_11848.pbnfTriadEval_iterate_one_and_four`,
     `Papers.arxiv_2602_11848.pbnfTriadEval_iterate_four_ne_pullbackCompl`).

9. **Definition 4.11 (`document.tex`, lines 300–305, `arXiv:2602.11848v1`)**:
   - **Source text**: Immediately following Lemma 4.10 (`-(p ∨ q) = ¬p ∧ q = p ⇍ q` and
     `-(p ∧ q) = p ∧ ¬q = p ⇏ q`), Definition 4.11 writes
     `i) -(p ∨ q) := ¬(¬p ∨ q) = p ∧ ¬q` and `ii) -(p ∧ q) := ¬(p ∨ ¬q) = ¬p ∧ q`.
   - **Formalization** (`Papers/arxiv_2602_11848/DemiNegationAndActions.lean`): Relative to the
     lowering translation `g ↦ g + p` (`Definition 4.2`) and Lemma 4.10 (lines 294–299), the two
     right-hand sides in Definition 4.11 are transposed. Refuted at $(1, 0)$ and as Boolean
     operators in `Papers.arxiv_2602_11848.singularActP_annihil_boolOrOp_ne_nimp_at_one_zero`,
     `Papers.arxiv_2602_11848.singularActP_annihil_boolAndOp_ne_convNimp_at_one_zero`,
     `Papers.arxiv_2602_11848.singularActP_annihil_boolOrOp_ne_not_or_not_left`, and
     `Papers.arxiv_2602_11848.singularActP_annihil_boolAndOp_ne_not_or_not_right`, and repaired
     in `Papers.arxiv_2602_11848.singularActP_annihil_deMorgan_repaired`.

10. **Theorem 4.12 Action Table (`document.tex`, lines 306–334, `arXiv:2602.11848v1`)**:
   - **Source text**: The $4 \times 16$ table of singular operators $\{=, -, \neg, +\}$ acting on
     all 16 binary operators (via the `p`-selector shifts `+ 0`, `+ p`, `+ 1`, `+ (p + 1)`, or the
     corresponding `q`-selector shifts on the standalone `q` and `¬q` columns as noted in
     Remark 4.13).
   - **Formalization** (`Papers/arxiv_2602_11848/DemiNegationAndActions.lean`): Fifty-one of the
     64 cells hold identically (with `-(p ⇔ q)` yielding `¬q` under `+ p` and `¬p` under `+ q`,
     matching the printed `¬p / ¬q`), while 13 cells differ from the algebraic action:
     - Row `$=$` (`+ 0`): `=(p ⇒ q)` and `=(p ⇐ q)` print `p ∧ q` instead of `p ⇒ q` and `p ⇐ q`.
     - Row `$-$` (`+ p`): `-(p ∨ q)` prints `p ∨ q` instead of `p ⇍ q` (`¬p ∧ q`, cf. Lemma 4.10(i));
       `-(p ⇒ q)` prints `1` instead of `p ↑ q`; `-(p ⇐ q)` prints `p ⇐ q` instead of `p ↓ q`;
       and `-(0)` prints `-p` (`= 0`) instead of `p` (cf. the Klein 4-group table on line 226).
     - Row `$\neg$` (`+ 1`): `¬(p ∨ q)` prints `1` instead of `p ↓ q`; `¬(p ⇒ q)` prints `p ⇒ q`
       instead of `p ⇏ q`; `¬(p ⇐ q)` prints `p ⇒ q` instead of `p ⇍ q`; and `¬(p ↑ q)` prints
       `p ⇒ q` instead of `p ∧ q`.
     - Row `$+$` (`+ (p + 1)`): `+(p ⇔ q)` prints `p ∧ q` instead of `q` (or `p` under
       `+ (q + 1)`); `+(p ↑ q)` prints `p ⇐ q` instead of `p ⇏ q`; and `+(0)` prints `+p` (`= 1`)
       instead of `¬p` (cf. the Klein 4-group table on line 230).
     Explicit `ZMod 2` counterexamples for all 13 cells (including verification that `-(p ⇐ q)`,
     `+(p ⇔ q)`, and `+(p ↑ q)` also differ under the `q`-selector shift) are proved in
     `Papers.arxiv_2602_11848.singularActP_table_ne_id_row`,
     `Papers.arxiv_2602_11848.singularActP_table_ne_annihil_row`,
     `Papers.arxiv_2602_11848.singularActP_table_ne_not_row`,
     `Papers.arxiv_2602_11848.singularActP_table_ne_create_row`, and
     `Papers.arxiv_2602_11848.singularActQ_table_ne_mixed_cols`. All 16 complete columns of the
     repaired $4 \times 16$ action table are proved in `Papers.arxiv_2602_11848.singularActP_col_*`
     and `Papers.arxiv_2602_11848.singularActQ_col_*`.
